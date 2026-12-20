# Schoen's normal crossing surface is not smoothable for g ≥ 3

Let $`A`$ be an abelian surface, $`C\subset A`$ a smooth curve of genus $`g`$, and $`V=A\cup_C(C\times C)`$ the surface obtained by gluing $`A`$ and $`C\times C`$ along $`C`$ and the diagonal. Schoen smoothed $`V`$ for $`g=2`$. Ciliberto, Mendes Lopes and Roulleau write that it is not known whether $`V`$ is smoothable for $`g\ge 3`$, and call this an intriguing question, especially for $`g=3`$ ([arXiv:1303.1750](https://arxiv.org/abs/1303.1750), Section 2).

**Theorem.** For $`g\ge 3`$, every flat deformation of $`V`$ over a disc is locally trivial. So $`V`$ is not smoothable, whether or not the total space is required to be smooth.

**Idea.** If a deformation looks like $`ux=t^k`$ along the double curve, then $`u=t^k/x`$ on $`C\times C`$. This gives a class in $`H^1(T_S(\Delta))`$, where $`S=C\times C`$, whose polar part is the extension class $`e`$ of $`0\to T_C\to T_A|_C\to K_C\to 0`$. Such a class can exist only if $`e\cdot F\cdot G=0`$ for all $`F\in H^0(K_C^2)`$ and $`G\in H^0(K_C)`$. This forces every holomorphic 1-form on $`C`$ to come from $`A`$. But $`A`$ has only two independent 1-forms, and $`C`$ has $`g\ge 3`$.

- [Complete proof](PROOF.md) ([PDF](paper/Schoen_smoothability.pdf), [LaTeX](paper/Schoen_smoothability.tex))
- [What Lean verifies, and what it does not](LEAN_REVIEW.md)
- [Lean code](lean/SchoenSmoothability)
- [Exact check of the polar part for k = 1, 2, 3, 4](verify/verify_polar.py)
- [Exact check of the genus condition for g = 2, …, 8](verify/verify_genus.py)

## Status

| | |
| :-- | :-- |
| Written proof | complete |
| Lean | 🟡 **partial**: the algebra and the homological argument are verified; the complex geometry is assumed as listed hypotheses |
| Python | exact tests of random and explicit instances; evidence, not a proof |
| Independent expert review | none yet |
| Earlier solutions | none found in a limited literature search; no priority is claimed |

## Reproduce

```sh
python3 verify/verify_polar.py
python3 verify/verify_genus.py
cd lean && lake exe cache get && lake build && lake env lean Audit.lean
```

Python needs only the standard library. Lean is pinned to 4.37.1 with Mathlib v4.37.1.

## Credits

The proof, the Lean code and the checks were produced by Claude (Anthropic). Kayra Çoban chose the problem and directed the work. An earlier version, which covered only smoothings with smooth total space, was developed by Kayra Çoban with Claude and ChatGPT (OpenAI).

Corrections are welcome: please open an issue. The step that most deserves a critical reading is Proposition 5.1.
