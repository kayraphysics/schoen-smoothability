# What Lean verifies

**Partial verification.** Lean does not verify the full theorem. It verifies the algebra, the homological argument, and the deduction of Theorem 1.1 (a), Theorem 1.2 (ii) and (iii) and Corollary 1.3 from a list of geometric facts. Those facts are hypotheses in Lean and are proved or cited in [the paper](PROOF.md).

The reason is that Mathlib does not have the deformation theory of complex spaces, Serre duality on curves, or the residue sequence of a divisor on a surface.

## Verified without extra hypotheses

| Lean theorem | Paper |
| :-- | :-- |
| [`normal_form`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (i): the coordinate change that brings $`ux`$ to $`t^kh(z)`$ |
| [`change_of_chart`](lean/SchoenSmoothability/Local.lean) | Prop. 3.1 (ii): the rule $`h'=ab\,h`$ |
| [`polar_part`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: the pole is $`-h\beta/x`$, for every order $`k\ge 1`$ |
| [`difference_eq`](lean/SchoenSmoothability/Local.lean), `difference_add`, `difference_mul`, `difference_param_mul` | Prop. 5.1: two ring maps that agree modulo $`t^k`$ differ by $`t^k`$ times a unique vector field on the central fibre |
| [`difference_cocycle`](lean/SchoenSmoothability/Local.lean) | Prop. 5.1: these vector fields satisfy $`\kappa_{ij}+\kappa_{jl}=\kappa_{il}`$ |
| [`cube_not_mem`](lean/SchoenSmoothability/Example.lean), `cube_not_mem_fermat` | Prop. 8.1 (iii), the algebraic core: $`x^3\notin(y,z,f)`$ |
| [`extends_of_comp_eq_zero`](lean/SchoenSmoothability/Homological.lean) | Lemma 6.1, in any abelian category |
| [`comp_eq_zero_of_extends`](lean/SchoenSmoothability/Homological.lean) | the converse of Lemma 6.1 |
| [`exists_retraction`](lean/SchoenSmoothability/Homological.lean) | an extension with class zero splits |
| [`hom_eq_zero_of_ext`](lean/SchoenSmoothability/Homological.lean) | proof of Cor. 1.3: the exact sequence for $`H^0(C,\Omega^1_Y\vert_C)=0`$ |
| [`exists_comp_ne_zero`](lean/SchoenSmoothability/Homological.lean) | Proof of Theorem 1.1: the dimension count $`g\ge 3>2`$, in any linear abelian category |
| [`connecting_eq_zero_of_lift`](lean/SchoenSmoothability/Homological.lean) | $`\partial`$ kills classes that lift to $`H^1(S,T_S(\Delta))`$ |
| [`connecting_ne_zero_of_map`](lean/SchoenSmoothability/Homological.lean) | Prop. 6.2: naturality, and injectivity of $`\partial'`$ |

The theorems in `Local.lean` are identities in commutative rings. The theorems in `Homological.lean` use Mathlib's `Ext` groups, with $`H^i(X,F)=\mathrm{Ext}^i(\mathcal{O}_X,F)`$.

## Verified from listed hypotheses

The setting is a curve $`C`$ in a smooth surface $`Y`$ such that $`K_Y|_C`$ is trivial. All theorems are in [`Main.lean`](lean/SchoenSmoothability/Main.lean).

| Lean theorem | Paper |
| :-- | :-- |
| `SurfaceInputs.forms_lift` | Prop. 6.2: if $`\partial(\iota\tau(e))=0`$, every 1-form on $`C`$ lifts to $`\Omega^1_Y\vert_C`$ |
| `DeformationInputs.lift_of_tau` | Prop. 5.1, from its two parts listed below |
| `DeformationInputs.forms_lift_of_not_locally_trivial` | Theorem 1.2 (ii) |
| `DeformationInputs.splits_of_not_locally_trivial` | Theorem 1.2 (iii) |
| `DeformationInputs.locally_trivial_of_abelian` | Theorem 1.1 (a) |
| `DeformationInputs.locally_trivial_of_K3` | Corollary 1.3, for every $`D_k`$ |

They assume the fields of the structures `SurfaceInputs`, `CechInputs`, `DeformationInputs` and `CubicInputs`, as far as they mention them. Three rows of the table are needed only for the theorem named there.

| Assumed in Lean | Where it is justified |
| :-- | :-- |
| only for Theorem 1.1 (a): $`T_A`$ is trivial of rank 2, $`H^0(\mathcal{O}_C)=\mathbb{C}`$, $`h^0(K_C)\ge 3`$ | standard |
| the two exact sequences on $`S`$, with $`h^1(\omega_\Delta)=h^2(\omega_S)=1`$ and $`H^2(\omega_S(\Delta))=0`$ | Section 6, Serre duality |
| Serre duality between $`H^1(K_C^{-1})`$ and $`H^0(K_C^2)`$ | standard |
| the residue computation $`\psi_*\iota\tau(e)=c\,(e\cdot F\cdot G)`$, $`c\ne 0`$ | Prop. 6.2 |
| $`\tau(\mathcal{V})=0`$ implies that $`\mathcal{V}`$ is locally trivial | Prop. 3.1 (iii) |
| Čech cocycles have classes in $`H^1`$, compatible with restriction to $`\Delta`$ | standard |
| if $`\tau(\mathcal{V})\ne 0`$, there is a cocycle $`(\kappa_{ij})`$ in $`T_S(\Delta)`$ with polar part (5.1) | Prop. 5.1, first part, with Prop. 3.1 (i) and Lemmas 4.1 and 4.2 |
| the cocycle (5.1) represents $`-\iota\tau(e)`$ | Prop. 5.1, second part |
| only for Theorem 1.2 (iii): Serre duality between $`H^1(K_C^{-2})`$ and $`H^0(K_C^3)`$, and surjectivity of $`H^0(K_C)\otimes H^0(K_C^2)\to H^0(K_C^3)`$ | standard; Lemma 6.3 |
| only for Corollary 1.3: $`H^0(\Omega^1_Y)=0`$, $`H^1(\Omega^1_Y(-C))=0`$, $`H^0(K_C)\ne 0`$ | Section 7, Serre vanishing |

The existence of the cocycle $`(\kappa_{ij})`$ is the geometric heart of the proof. Lean proves the algebra behind it in `Local.lean`: the differences are vector fields, they satisfy the cocycle rule, and their pole is $`-h\beta/x`$. These statements are about rings. Lean does not connect them to the field `kappa`, because that needs the comparison deformation and the charts, which are geometric.

## Not in Lean

- Theorem 1.2 (i).
- The geometry of the example in Section 8: that $`C`$ embeds in $`A`$, and that $`x^3\notin(y,z,f)`$ computes the obstruction.
- Parts (b) and (c) of Theorem 1.1, which pass from the rings $`\mathbb{C}[t]/(t^{k+1})`$ to a disc by the Morse lemma with parameters.
- That the actual surface $`V`$ satisfies the hypotheses above, or that the input structures have an instance.

## Audit

`lake build` succeeds. There is no `sorry`, and [`Audit.lean`](lean/Audit.lean) reports only `propext`, `Classical.choice` and `Quot.sound` for all 23 theorems listed there. The hypotheses above are structure fields, so they do **not** show up in that axiom list. This is why they are written out here.
