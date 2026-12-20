# What Lean verifies

**Partial verification.** Lean does not verify the full theorem. It verifies the algebra, the homological argument, and the deduction of Theorem 1.1 (a) from a list of geometric facts. Those facts are hypotheses in Lean and are proved or cited in [the paper](PROOF.md).

The reason is that Mathlib does not have the deformation theory of complex spaces, Serre duality on curves, or the residue sequence of a divisor on a surface.

## Verified without extra hypotheses

| Lean theorem | Paper |
| :-- | :-- |
| [`normal_form`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (i): the coordinate change that brings $`ux`$ to $`t^kh(z)`$ |
| [`change_of_chart`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (ii): the rule $`h'=ab\,h`$ |
| [`polar_part`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: the pole is $`-h\beta/x`$, for every order $`k\ge 1`$ |
| [`leibniz_of_sub`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: the difference of two comparison maps is a derivation |
| [`extends_of_comp_eq_zero`](lean/SchoenSmoothability/Homological.lean) | Lemma 6.1, in any abelian category |
| [`exists_comp_ne_zero`](lean/SchoenSmoothability/Homological.lean) | Cor. 6.2: the dimension count $`g\ge 3>2`$, in any linear abelian category |
| [`connecting_eq_zero_of_lift`](lean/SchoenSmoothability/Homological.lean) | $`\partial`$ kills classes that lift to $`H^1(S,T_S(\Delta))`$ |
| [`connecting_ne_zero_of_map`](lean/SchoenSmoothability/Homological.lean) | Prop. 6.3: naturality, and injectivity of $`\partial'`$ |

The theorems in `Local.lean` are identities in commutative rings. The theorems in `Homological.lean` use Mathlib's `Ext` groups, with $`H^i(X,F)=\mathrm{Ext}^i(\mathcal{O}_X,F)`$.

## Verified from listed hypotheses

[`DeformationInputs.locally_trivial`](lean/SchoenSmoothability/Main.lean) is Theorem 1.1 (a): for $`g\ge 3`$ and every $`k`$, every deformation over $`D_k`$ is locally trivial. It assumes the fields of `SurfaceInputs` and `DeformationInputs`:

| Assumed in Lean | Where it is justified |
| :-- | :-- |
| $`T_A`$ is trivial, $`H^0(\mathcal{O}_C)=\mathbb{C}`$, $`h^0(K_C)=g`$ | standard |
| the two exact sequences on $`S`$, with $`h^1(\omega_\Delta)=h^2(\omega_S)=1`$ and $`H^2(\omega_S(\Delta))=0`$ | Section 6, Serre duality |
| Serre duality between $`H^1(K_C^{-1})`$ and $`H^0(K_C^2)`$ | standard |
| the residue computation $`\psi_*\iota\tau(e)=c\,(e\cdot F\cdot G)`$, $`c\ne 0`$ | Prop. 6.3 |
| $`\tau(\mathcal{V})=0`$ implies that $`\mathcal{V}`$ is locally trivial | Prop. 3.1 (iii) |
| $`\tau(\mathcal{V})\ne 0`$ implies that the polar class lifts to $`H^1(S,T_S(\Delta))`$ | Prop. 5.1, with Lemmas 4.1 and 4.2 |

The last line is the geometric heart of the proof. Lean checks its local computation (`polar_part`), but not the gluing.

## Not in Lean

- Parts (b) and (c) of Theorem 1.1, which pass from the rings $`\mathbb{C}[t]/(t^{k+1})`$ to a disc by the Morse lemma with parameters.
- That the actual surface $`V`$ satisfies the hypotheses above, or that the structures `SurfaceInputs` and `DeformationInputs` have an instance.

## Audit

`lake build` succeeds. There is no `sorry`, and [`Audit.lean`](lean/Audit.lean) reports only `propext`, `Classical.choice` and `Quot.sound` for all twelve theorems listed there. The hypotheses above are structure fields, so they do **not** show up in that axiom list. This is why they are written out here.
