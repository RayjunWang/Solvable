"""Build the one-file Lean proof, preserving only Mathlib and the platform definition."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PLATFORM = "Definitions.Def_HellmanLevy_CBER_IsHyperfinite"
IMPORT = re.compile(r"^import[ \t]+([\w.]+)[ \t]*(?:--[^\n]*)?$", re.M)
seen, active, imports, bodies = set(), set(), [], []

def read(module):
    return (ROOT / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8-sig")

def walk(module):
    if module in seen:
        return
    if module == PLATFORM or module.startswith(("Mathlib.", "Batteries.", "Lean.", "Std.")):
        imports.append("import " + module)
        seen.add(module)
        return
    if module in active:
        raise ValueError("Circular dependency at " + module)
    active.add(module)
    code = read(module)
    for dep in IMPORT.findall(code):
        walk(dep)
    code = IMPORT.sub("", code).strip()
    code = re.sub(r"^set_option autoImplicit false[ \t]*\n", "", code, flags=re.M)
    opened = 0
    for cmd, name in re.findall(r"^(namespace|(?:noncomputable )?section|end)(?:[ \t]+([\w.]+))?[ \t]*$",code,re.M):
        opened += (-1 if cmd == "end" else 1) * (1 + name.count("."))
    if not 0 <= opened <= 1:
        raise ValueError(f"{module} has {opened} unclosed scopes")
    bodies.append(f"/- Source module {module} -/\nsection\n{code.strip()}\n" + "end\n" * (opened+1))
    active.remove(module)
    seen.add(module)

def render():
    main = read("SolvableHyperfinite")
    for dep in IMPORT.findall(main):
        walk(dep)
    theorem = main.split("theorem solvableOrbit_hyperfinite", 1)[1].split(" := by",1)[0].rstrip()
    opts = ["set_option autoImplicit false"]
    for lint in ["style.haveILetI","unnecessarySeqFocus","unnecessarySimpa","unusedSectionVars","unusedSimpArgs","unusedVariables"]:
        opts.append("set_option linter." + lint + " false")
    result = "\n".join(imports) + "\n\n" + "\n".join(opts) + "\n\n"
    result += "\n".join(bodies)
    result += f"\ntheorem solution{theorem} := by\n  exact SolvableHyperfinite.Orbit.exhaust G X\n"
    return result

if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".lake" / "solution.lean"
    text = render()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))
    print(f"{len(bodies)} proof modules, {len(imports)} external imports, {len(text.splitlines())} lines, {path.stat().st_size} bytes.")
