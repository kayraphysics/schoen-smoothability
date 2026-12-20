# What Lean verifies

**Partial verification.** Lean does not verify the full theorem. It verifies the algebra, the homological argument, and the deduction of Theorem 1.2 (ii) and Theorem 1.1 (a) from a list of geometric facts. Those facts are hypotheses in Lean and are proved or cited in [the paper](PROOF.md).

The reason is that Mathlib does not have the deformation theory of complex spaces, Serre duality on curves, or the residue sequence of a divisor on a surface.

## Verified without extra hypotheses

| Lean theorem | Paper |
| :-- | :-- |
| [`normal_form`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (i): the coordinate change that brings $`ux`$ to $`t^kh(z)`$ |
| [`change_of_chart`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (ii): the rule $`h'=ab\,h`$ |
| [`polar_part`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: the pole is $`-h\beta/x`$, for every order $`k\ge 1`$ |
| [`leibniz_of_sub`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: the difference of two comparison maps is a derivation |
| [`extends_of_comp_eq_zero`](lean/SchoenSmoothability/Homological.lean) | Lemma 6.1, in any abelian category |
| [`comp_eq_zero_of_extends`](lean/SchoenSmoothability/Homological.lean) | the converse of Lemma 6.1 |
| [`exists_comp_ne_zero`](lean/SchoenSmoothability/Homological.lean) | Proof of Theorem 1.1: the dimension count $`g\ge 3>2`$, in any linear abelian category |
| [`connecting_eq_zero_of_lift`](lean/SchoenSmoothability/Homological.lean) | $`\partial`$ kills classes that lift to $`H^1(S,T_S(\Delta))`$ |
| [`connecting_ne_zero_of_map`](lean/SchoenSmoothability/Homological.lean) | Prop. 6.2: naturality, and injectivity of $`\partial'`$ |

The theorems in `Local.lean` are identities in commutative rings. The theorems in `Homological.lean` use Mathlib's `Ext` groups, with $`H^i(X,F)=\mathrm{Ext}^i(\mathcal{O}_X,F)`$.

## Verified from listed hypotheses

The setting is a curve $`C`$ in a smooth surface $`Y`$ such that $`K_Y|_C`$ is trivial. All three theorems are in [`Main.lean`](lean/SchoenSmoothability/Main.lean).

| Lean theorem | Paper |
| :-- | :-- |
| `SurfaceInputs.forms_lift` | Prop. 6.2: if $`\partial(\iota\tau(e))=0`$, every 1-form on $`C`$ lifts to $`\Omega^1_Y\vert_C`$ |
| `DeformationInputs.forms_lift_of_not_locally_trivial` | Theorem 1.2 (ii) |
| `DeformationInputs.locally_trivial_of_abelian` | Theorem 1.1 (a) |

They assume the fields of `SurfaceInputs` and, for the last two, of `DeformationInputs`. The last one also assumes the first line of this table:

| Assumed in Lean | Where it is justified |
| :-- | :-- |
| only for Theorem 1.1 (a): $`T_A`$ is trivial of rank 2, $`H^0(\mathcal{O}_C)=\mathbb{C}`$, $`h^0(K_C)\ge 3`$ | standard |
| the two exact sequences on $`S`$, with $`h^1(\omega_\Delta)=h^2(\omega_S)=1`$ and $`H^2(\omega_S(\Delta))=0`$ | Section 6, Serre duality |
| Serre duality between $`H^1(K_C^{-1})`$ and $`H^0(K_C^2)`$ | standard |
| the residue computation $`\psi_*\iota\tau(e)=c\,(e\cdot F\cdot G)`$, $`c\ne 0`$ | Prop. 6.2 |
| $`\tau(\mathcal{V})=0`$ implies that $`\mathcal{V}`$ is locally trivial | Prop. 3.1 (iii) |
| $`\tau(\mathcal{V})\ne 0`$ implies that the polar class lifts to $`H^1(S,T_S(\Delta))`$ | Prop. 5.1, with Lemmas 4.1 and 4.2 |

The last line is the geometric heart of the proof. Lean checks its local computation (`polar_part`), but not the gluing.

## Not in Lean

- Theorem 1.2 (i) and (iii), and Corollary 1.3 on K3 surfaces.
- Parts (b) and (c) of Theorem 1.1, which pass from the rings $`\mathbb{C}[t]/(t^{k+1})`$ to a disc by the Morse lemma with parameters.
- That the actual surface $`V`$ satisfies the hypotheses above, or that the structures `SurfaceInputs` and `DeformationInputs` have an instance.

## Audit

`lake build` succeeds. There is no `sorry`, and [`Audit.lean`](lean/Audit.lean) reports only `propext`, `Classical.choice` and `Quot.sound` for all twelve theorems listed there. The hypotheses above are structure fields, so they do **not** show up in that axiom list. This is why they are written out here.
