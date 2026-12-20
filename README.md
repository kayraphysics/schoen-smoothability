# Schoen's normal crossing surface is not smoothable for g ≥ 3

Let $`A`$ be an abelian surface, $`C\subset A`$ a smooth curve of genus $`g`$, and $`V=A\cup_C(C\times C)`$ the surface obtained by gluing $`A`$ and $`C\times C`$ along $`C`$ and the diagonal. Schoen smoothed $`V`$ for $`g=2`$. Ciliberto, Mendes Lopes and Roulleau write that it is not known whether $`V`$ is smoothable for $`g\ge 3`$, and call this an intriguing question, especially for $`g=3`$ ([arXiv:1303.1750](https://arxiv.org/abs/1303.1750), Section 2).

**Theorem.** For $`g\ge 3`$, every flat deformation of $`V`$ over a disc is locally trivial. So $`V`$ is not smoothable, whether or not the total space is required to be smooth.

**General form.** The argument works for a smooth curve $`C`$ of genus $`g\ge 2`$ in any smooth surface $`Y`$ with $`K_Y\cdot C\ge 0`$. If $`Y\cup_C(C\times C)`$ has a flat deformation that is not locally trivial, for example a smoothing, then:

1. $`K_Y|_C`$ is trivial;
2. every holomorphic 1-form on $`C`$ lifts to a section of $`\Omega^1_Y|_C`$;
3. for $`g\ge 3`$, the normal bundle sequence $`0\to T_C\to T_Y|_C\to N_{C/Y}\to 0`$ splits.

Smoothable examples that satisfy all three conditions exist for every $`g\ge 2`$ (Remark 9.2).

**K3 surfaces.** If $`H`$ is an ample line bundle on a projective K3 surface $`Y`$, then $`Y\cup_C(C\times C)`$ is not smoothable for any smooth $`C\in|mH|`$ with $`m`$ large enough. This argument does not cover every curve on a K3 surface: the splitting in 3 does occur for some of them, and there the question stays open here.

**Idea.** If a deformation looks like $`ux=t^k`$ along the double curve, then $`u=t^k/x`$ on $`C\times C`$. This gives a class in $`H^1(T_S(\Delta))`$, where $`S=C\times C`$, whose polar part is the extension class $`e`$ of $`0\to T_C\to T_A|_C\to K_C\to 0`$. Such a class can exist only if $`e\cdot F\cdot G=0`$ for all $`F\in H^0(K_C^2)`$ and $`G\in H^0(K_C)`$. This forces every holomorphic 1-form on $`C`$ to come from $`A`$. But $`A`$ has only two independent 1-forms, and $`C`$ has $`g\ge 3`$.

**An example to check by hand (g = 3).** Let $`C`$ be the Fermat quartic $`x^4+y^4+z^4=0`$, let $`E`$ be its quotient by $`x\mapsto -x`$, and let $`A=J(C)/E`$. This is an abelian surface that contains $`C`$. The 1-forms on $`C`$ correspond to $`x,y,z`$, and those from $`A`$ are spanned by $`y`$ and $`z`$. With $`F=x^2`$ and $`G=x`$ the obstruction $`e\cdot F\cdot G`$ is non-zero because $`x^3`$ is not in the ideal $`(y,z)`$. Details are in Section 8 of the proof.

- [Complete proof](PROOF.md) ([PDF](paper/Schoen_smoothability.pdf), [LaTeX](paper/Schoen_smoothability.tex))
- [What Lean verifies, and what it does not](LEAN_REVIEW.md)
- [Lean code](lean/SchoenSmoothability)
- [Exact check of the polar part for k = 1, 2, 3, 4](verify/verify_polar.py)
- [Exact check of the genus condition for g = 2, …, 8](verify/verify_genus.py)
- [Exact check of the genus 3 example](verify/verify_example.py)

## Status

| | |
| :-- | :-- |
| Written proof | complete |
| Lean | 🟡 **partial**: the algebra and the homological argument are verified; the complex geometry is assumed as listed hypotheses |
| Python | exact tests of random and explicit instances; evidence, not a proof |
| Independent expert review | none yet |
| Earlier solutions | none found in a limited literature search, which for the general form was only brief; no priority is claimed |

## Reproduce

```sh
python3 verify/verify_polar.py
python3 verify/verify_genus.py
python3 verify/verify_example.py
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

Python needs only the standard library. Lean is pinned to 4.37.1 with Mathlib v4.37.1.

## Credits

I chose this problem and directed most of the work. A large part of the solution is due to Anthropic's Claude: it developed and checked the proof in its present form and wrote the paper, the Lean code and the Python checks.

Corrections are welcome: please open an issue. The step that most deserves a critical reading is Proposition 5.1.
