# Hyperfiniteness of Borel actions of countable solvable groups

**Theorem 1.1.** Every Borel action of a countable solvable group on a standard Borel space has a hyperfinite orbit equivalence relation.

For an action of $G$ on $X$, the proof constructs Borel equivalence relations $F_0 \subseteq F_1 \subseteq \cdots$ with finite classes such that

$$
x\mathrel{E_G^X}y \quad\Longleftrightarrow\quad \exists n\in\mathbb{N},\ x\mathrel{F_n}y.
$$

This equivalence holds for all points. The action can have arbitrary stabilizers.

[Lean theorem](SolvableHyperfinite.lean) · [Proof guide](PROOF.md) · [Prove2Me theorem](https://prove2.me/theorems/14c52aea-c2bb-556c-b99e-fb92eb18b961)

## Build and verify

The project uses Lean `v4.33.1` and Mathlib [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With Git and elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the full statement of `SolvableHyperfinite.solvableOrbit_hyperfinite` and its axiom dependencies. It also checks a second formulation that spells out termination of the derived series, measurability of each translate, and all five conditions on the exhaustion. Both theorems have the axiom list `[propext, Classical.choice, Quot.sound]`.

## Guide to the formalization

The key induction applies to recurrent binary records. When passing to a quotient group, the proof keeps the original point and adds a countable group coordinate. This avoids any assumption that the space of orbits of a normal subgroup is standard Borel.

| Step | Lean sources |
| --- | --- |
| Compare records and define the increasing sequence of bounded Borel equivalence relations | [Records](SolvableProof/Records.lean), [System](SolvableProof/System.lean), [Tower](SolvableProof/Tower.lean) |
| Prove the criterion for lifting comparisons using finite lists of return translations | [Returns](SolvableProof/Returns.lean), [Descent](SolvableProof/Descent.lean), [ChartTheorem](SolvableProof/ChartTheorem.lean) |
| Construct quotient records and obtain uniform bounds on the return tests | [Days](SolvableProof/Days.lean), [Quotient](SolvableProof/Quotient.lean), [Forced](SolvableProof/Forced.lean), [Catalog](SolvableProof/Catalog.lean) |
| Establish the abelian case and induct on the derived length | [Abelian](SolvableProof/Abelian.lean), [Induction](SolvableProof/Induction.lean) |
| Apply the result to a Borel injection of the space into binary sequences and prove finiteness of each class | [Orbit](SolvableProof/Orbit.lean), [Exhaust](SolvableProof/Exhaust.lean) |

The [definition of hyperfiniteness](Definitions/Def_HellmanLevy_CBER_IsHyperfinite.lean) and [definition of a Borel relation](Definitions/Def_HellmanLevy_CBER_IsBorelRel.lean) reproduce the Prove2Me definitions used in the theorem. The [MetabelianProof](MetabelianProof/) modules and supporting definitions reuse geometric and coloring lemmas from the earlier metabelian and finite Hirsch length formalizations.

## Reproduce the Prove2Me submission

After building the project, run the exporter with Python 3 and check its output with Lean.

```sh
python tools/standalone.py
lake env lean -R .lake -o .lake/solution.olean .lake/solution.lean
```

The [exporter](tools/standalone.py) combines the proof modules into a single file with the entry point `solution`. It keeps the imports of Mathlib and the platform definition of hyperfiniteness. The exported theorem has the same hypotheses and conclusion as the modular theorem.

Prove2Me verified the proof on 14 December 2026. Submission `04bc3957-98d6-476d-9afc-be9f4037141d` received the verdict **`ACCEPTED`**.

SHA-256 of the exported UTF-8 file

```text
65c4f20fd0dbec059fbbd910f66ef7efcb733cf4351134a5096dc414781955dc
```

## License

[Apache License 2.0](LICENSE)
