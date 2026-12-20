# The smoothability problem for Schoen's normal crossing surface in genus $`g\ge 3`$

Kayra Çoban, December 2026. The same text is available as [PDF](paper/Schoen_smoothability.pdf) and [LaTeX](paper/Schoen_smoothability.tex).

**Abstract.**  Let $`A`$ be a complex abelian surface, $`C\subset A`$ a smooth curve of genus $`g\ge 2`$, and $`V`$ the normal crossing surface obtained by gluing $`A`$ and $`C\times C`$ along $`C\subset A`$ and the diagonal of $`C\times C`$. For $`g=2`$ this is the surface that Schoen smoothed to construct his family of surfaces of general type. Ciliberto, Mendes Lopes and Roulleau wrote that it is not known whether $`V`$ is smoothable for $`g\ge 3`$, and found the case $`g=3`$ especially intriguing. I prove that it is not smoothable. In fact I prove more: for $`g\ge 3`$ every flat deformation of $`V`$ over a disc is locally trivial along the double curve, so this curve survives in all nearby fibres, whether or not the total space is smooth. The obstruction comes from the extension class of $`0\to T_C\to T_A|_C\to K_C\to 0`$, and it does not vanish because a curve of genus $`g\ge 3`$ carries holomorphic $`1`$-forms that do not come from $`A`$. The argument works for any smooth surface $`Y`$ in place of $`A`$, as long as $`K_Y\cdot C\ge 0`$. It shows that $`Y\cup_C(C\times C)`$ can be smoothed only if $`K_Y|_C`$ is trivial and every holomorphic $`1`$-form on $`C`$ lifts to $`\Omega^1_Y|_C`$. For $`g\ge 3`$ this forces the normal bundle sequence of $`C`$ in $`Y`$ to split. For $`g=3`$ I give an explicit example, coming from the Fermat quartic, in which the obstruction can be checked by hand. As a further application I obtain non-smoothable examples on every projective K3 surface.

## 1. Introduction

I work over $`\mathbb{C}`$ and in the analytic topology. Let $`A`$ be an abelian surface and $`C\subset A`$ a smooth connected curve of genus $`g\ge 2`$. Put $`S=C\times C`$, let $`\Delta\subset S`$ be the diagonal, and identify $`\Delta`$ with $`C`$. Let

```math
V=A\cup_C(C\times C)
```

be the surface obtained by gluing $`A`$ and $`S`$ along $`C\subset A`$ and $`\Delta\subset S`$. Near a point of $`C`$ it looks like $`\{ux=0\}\subset\mathbb{C}^3`$, so $`V`$ is a normal crossing surface with double curve $`C`$.

For $`g=2`$ and $`A=J(C)`$, Schoen [7] proved that $`V`$ can be smoothed, and the smooth fibres are the surfaces now called Schoen surfaces. Ciliberto, Mendes Lopes and Roulleau [4] considered the same $`V`$ for every $`g\ge 2`$. They write that it is not known whether $`V`$ is smoothable for $`g\ge 3`$, and they single out $`g=3`$ as especially intriguing. In [4], smoothable means that $`V`$ is the central fibre of a projective family over a disc with smooth total space and smooth general fibre. Here is the answer, in a stronger form. Write $`D_k=\mathrm{Spec}\,\mathbb{C}[t]/(t^{k+1})`$.

**Theorem 1.1.**  Let $`A`$ be an abelian surface, $`C\subset A`$ a smooth connected curve of genus $`g\ge 3`$, and $`V=A\cup_C(C\times C)`$.

**(a)** For every $`k\ge 0`$, every flat deformation of $`V`$ over $`D_k`$ is locally trivial.

**(b)** Let $`f:\mathcal{X}\to B`$ be a flat holomorphic map from a complex space to a disc, with $`f^{-1}(0)=V`$. Then near every point $`p\in C`$ the map $`f`$ is isomorphic to the projection $`(V,p)\times B\to B`$. In particular $`f^{-1}(t)`$ is singular for all $`t`$ close to $`0`$.

**(c)** Consequently $`V`$ is not smoothable. This holds without any assumption on the singularities of the total space $`\mathcal{X}`$, and without assuming that $`f`$ is projective.

The proof uses very little about $`A`$. Let $`Y`$ be any smooth connected complex surface and $`C\subset Y`$ a smooth compact connected curve of genus $`g\ge 2`$. Put $`V_Y=Y\cup_C(C\times C)`$, glued in the same way.

**Theorem 1.2.**  Suppose $`K_Y\cdot C\ge 0`$ and $`V_Y`$ has a flat deformation over some $`D_k`$ that is not locally trivial. This is the case if $`V_Y`$ is the central fibre of a flat family over a disc whose other fibres are smooth. Then:

**(i)** $`K_Y|_C`$ is trivial;

**(ii)** the map $`H^0(C,\Omega^1_Y|_C)\to H^0(C,K_C)`$ is surjective;

**(iii)** if $`g\ge 3`$, the sequence $`0\to T_C\to T_Y|_C\to N_{C/Y}\to 0`$ splits.

Theorem 1.1 follows from (ii), because $`\Omega^1_A|_C`$ is trivial of rank $`2`$ and so has only a two-dimensional space of sections. Here is a second application.

**Corollary 1.3.**  Let $`Y`$ be a projective K3 surface and $`H`$ an ample line bundle on $`Y`$. For all sufficiently large $`m`$ and every smooth curve $`C\in|mH|`$, the surface $`Y\cup_C(C\times C)`$ is not the central fibre of a flat family over a disc with smooth general fibre.

The idea is simple. I explain it for $`V=A\cup_C(C\times C)`$. Suppose a deformation of $`V`$ begins to smooth the double curve at order $`t^k`$, so that near $`C`$ it looks like $`ux=t^k`$. Away from $`\Delta`$ we have $`u=t^k/x`$ on the component $`S`$. So the way $`A`$ is glued to $`S`$ along $`C`$ leaves a trace on $`S`$: a first-order deformation of $`S\setminus\Delta`$ with a simple pole along $`\Delta`$. Its polar part is the extension class of $`0\to T_C\to T_A|_C\to N_{C/A}\to 0`$. A polar part that comes from a global object on $`S`$ has to satisfy a condition in $`H^2(S,T_S)`$. I show that for $`g\ge 3`$ this condition fails. The order $`k`$ plays no role, because $`C\times C`$ has unobstructed deformations. Section 8 contains an explicit example with $`g=3`$, where the whole obstruction reduces to the fact that $`x^3`$ is not in the ideal $`(y,z)`$.

## 2. Notation

From now on $`Y`$ is a smooth connected complex surface, $`C\subset Y`$ is a smooth compact connected curve of genus $`g\ge 2`$ with $`K_Y\cdot C\ge 0`$, and $`V=Y\cup_C(C\times C)`$. The case $`Y=A`$ is included. As before $`S=C\times C`$. Write $`K=K_C`$. We have $`N_{\Delta/S}\cong T_C=K^{-1}`$, so adjunction gives

```math
N_{C/Y}\otimes N_{\Delta/S}\cong N_{C/Y}\otimes K^{-1}\cong K_Y^{-1}|_C . \tag{2.1}
```

Let

```math
e\in H^1(C,T_C\otimes N_{C/Y}^{\vee})
```

be the class of the extension

```math
0\to T_C\to T_Y|_C\to N_{C/Y}\to 0 . \tag{2.2}
```

Put $`T_S(\Delta)=T_S\otimes\mathcal{O}_S(\Delta)`$, and recall that $`\mathcal{O}_S(\Delta)|_\Delta\cong N_{\Delta/S}`$: if $`x`$ is a local equation of $`\Delta`$, then $`1/x`$ corresponds to the normal vector $`[\partial_x]`$. The inclusion $`T_\Delta\subset T_S|_\Delta`$ induces

```math
\iota: T_\Delta\otimes N_{\Delta/S}\to T_S(\Delta)|_\Delta .
```

Finally let

```math
\partial: H^1(\Delta,T_S(\Delta)|_\Delta)\to H^2(S,T_S)
```

be the connecting map of $`0\to T_S\to T_S(\Delta)\to T_S(\Delta)|_\Delta\to 0`$.

If $`\mathcal{V}`$ is a flat deformation of a complex space $`Z`$ over $`D_k`$, then multiplication by $`t^k`$ induces an isomorphism $`\mathcal{O}_Z\cong t^k\mathcal{O}_{\mathcal{V}}`$, and $`t^k\mathcal{O}_{\mathcal{V}}`$ is the kernel of the restriction to $`D_{k-1}`$. I use this constantly. So for $`f\in\mathcal{O}_{\mathcal{V}}`$ the product $`t^kf`$ depends only on $`f|_Z`$.

## 3. The local shape of a deformation

**Proposition 3.1.**  Let $`k\ge 1`$ and let $`\mathcal{V}`$ be a flat deformation of $`V`$ over $`D_k`$ whose restriction $`\mathcal{V}_{k-1}`$ to $`D_{k-1}`$ is locally trivial.

**(i)** Near every $`p\in C`$ there are functions $`z,u,x`$ on $`\mathcal{V}`$ and a function $`h`$ of one variable such that $`\mathcal{V}`$ is given near $`p`$ by

```math
\{ux=t^kh(z)\}\subset\mathbb{C}^3\times D_k ,
```

where on $`V`$ we have $`Y=\{x=0\}`$, $`S=\{u=0\}`$, and $`z`$ restricts to a coordinate on $`C`$. Every function on $`\mathcal{V}`$ near $`p`$ can be written uniquely as

```math
f_0(z,t)+u\,f_1(z,u,t)+x\,f_2(z,x,t), \tag{3.1}
```

with $`f_0,f_1,f_2`$ polynomials of degree $`\le k`$ in $`t`$.

**(ii)** The local sections $`h\,[\partial_u]\otimes[\partial_x]`$ do not depend on the choices and glue to a global section

```math
\tau(\mathcal{V})\in H^0(C,N_{C/Y}\otimes N_{\Delta/S})\cong H^0(C,K_Y^{-1}|_C) .
```

**(iii)** $`\mathcal{V}`$ is locally trivial if and only if $`\tau(\mathcal{V})=0`$.

*Proof.*  (i) By assumption there are functions $`z,u,x`$ on $`\mathcal{V}_{k-1}`$ near $`p`$ with $`ux=0`$ that identify $`\mathcal{V}_{k-1}`$ with $`\{ux=0\}\times D_{k-1}`$. Lift them to $`\mathcal{V}`$. Then $`ux`$ vanishes on $`\mathcal{V}_{k-1}`$, so $`ux=t^kH`$ with $`H\in\mathcal{O}_V`$. Write $`H=h(z)+uH_1(z,u)+xH_2(z,x)`$ and replace $`u`$ by $`u-t^kH_2`$ and $`x`$ by $`x-t^kH_1`$. Since $`t^{2k}=0`$, the new product is

```math
ux-t^k(uH_1+xH_2)=t^kh(z).
```

The functions $`z,u,x`$ give a map from $`\{ux=t^kh(z)\}`$ to $`\mathcal{V}`$ on the level of structure rings. Both sides are flat over $`D_k`$, since (3.1) shows that the first is free over $`\mathbb{C}[t]/(t^{k+1})`$, and the map is an isomorphism modulo $`t`$. So it is an isomorphism.

(ii) Let $`z',u',x',h'`$ be another choice. On $`\mathcal{V}_{k-1}`$ we have $`ux=0`$ and $`u'x'=0`$. By (3.1), the functions on $`\mathcal{V}_{k-1}`$ that vanish on the part of $`\mathcal{V}_{k-1}`$ lying over $`S\setminus\Delta`$ form the ideal $`(u)`$. Over $`S\setminus\Delta`$ the function $`x'`$ is invertible, because it is invertible modulo $`t`$. Hence $`u'=0`$ there, so $`u'=au`$ on $`\mathcal{V}_{k-1}`$. In the same way $`x'=bx`$ on $`\mathcal{V}_{k-1}`$. Lifting $`a`$ and $`b`$ to $`\mathcal{V}`$ we get

```math
u'=au+t^kp,\qquad x'=bx+t^kq,\qquad u'x'=t^k\bigl(ab\,h+aq\,u+bp\,x\bigr).
```

The left side is also $`t^kh'(z')`$. Dividing by $`t^k`$ and restricting to $`C`$ gives $`h'=ab\,h`$ on $`C`$. On $`V`$ we have $`u'=au`$ and $`x'=bx`$, so $`[\partial_u]=a[\partial_{u'}]`$ in $`N_{C/Y}`$ and $`[\partial_x]=b[\partial_{x'}]`$ in $`N_{\Delta/S}`$. Therefore $`h[\partial_u]\otimes[\partial_x]=h'[\partial_{u'}]\otimes[\partial_{x'}]`$. The target bundle is $`K_Y^{-1}|_C`$ by (2.1).

(iii) If $`\tau(\mathcal{V})=0`$, then $`h=0`$ in every chart, so $`\mathcal{V}`$ is locally trivial near $`C`$. Away from $`C`$ the surface $`V`$ is smooth, and there every deformation is locally trivial. Conversely, if $`\mathcal{V}`$ is locally trivial, we can choose charts with $`h=0`$, and (ii) gives $`\tau(\mathcal{V})=0`$.  ∎

The sheaf $`N_{C/Y}\otimes N_{\Delta/S}`$ is Friedman's $`T^1_V`$ [5], and $`\tau(\mathcal{V})`$ is the usual $`T^1`$-class. By (2.1) this sheaf is a line bundle on $`C`$ of degree $`-K_Y\cdot C\le 0`$. So if $`\tau(\mathcal{V})\ne 0`$, then $`K_Y|_C`$ is trivial and $`\tau(\mathcal{V})`$ vanishes nowhere. This is the only place where $`K_Y\cdot C\ge 0`$ is used. For $`Y=A`$ the bundle $`T^1_V`$ is trivial, which means that $`V`$ is $`d`$-semistable, so the standard necessary condition for smoothability gives nothing.

## 4. The component $`C\times C`$

**Lemma 4.1.**  Let $`\mathcal{V}`$ be as in Proposition 3.1. The functions on $`\mathcal{V}_{k-1}`$ that vanish on the part over $`S\setminus\Delta`$ form the ideal sheaf of a closed subspace $`\mathcal{S}_{k-1}\subset\mathcal{V}_{k-1}`$, and $`\mathcal{S}_{k-1}`$ is a flat deformation of $`S`$ over $`D_{k-1}`$.

*Proof.*  Near $`p\in C`$ we saw that this ideal is $`(u)`$. The quotient of $`\mathcal{O}_{\mathcal{V}_{k-1}}`$ by $`(u)`$ consists of the functions $`f_0(z,t)+xf_2(z,x,t)`$ modulo $`t^k`$, that is, all functions in $`z,x,t`$ modulo $`t^k`$. So $`\mathcal{S}_{k-1}`$ is flat over $`D_{k-1}`$ with fibre $`S`$ near $`p`$. Over $`Y\setminus C`$ the ideal is everything, and over $`S\setminus\Delta`$ it is zero.  ∎

**Lemma 4.2.**  Every flat deformation of $`S=C\times C`$ over $`D_{k-1}`$ extends to $`D_k`$.

*Proof.*  I show by induction on $`m`$ that every deformation of $`S`$ over $`D_m`$ is a product $`\mathcal{C}_1\times_{D_m}\mathcal{C}_2`$ of deformations of $`C`$. This proves the lemma, because $`H^2(C,T_C)=0`$ and so $`\mathcal{C}_1`$ and $`\mathcal{C}_2`$ extend to $`D_{m+1}`$. The case $`m=0`$ is clear. Suppose the restriction to $`D_{m-1}`$ is $`\mathcal{C}_1\times\mathcal{C}_2`$. Extend both factors to $`D_m`$. The group $`H^1(S,T_S)`$ acts transitively on the isomorphism classes of extensions of $`\mathcal{C}_1\times\mathcal{C}_2`$ to $`D_m`$. Since $`H^0(C,T_C)=0`$, the Künneth formula gives

```math
H^1(S,T_S)=H^1(C,T_C)\oplus H^1(C,T_C),
```

and the two summands act by changing the extensions of $`\mathcal{C}_1`$ and of $`\mathcal{C}_2`$. So every extension is a product.  ∎

## 5. The polar part

Let $`\mathcal{V}`$ be as in Proposition 3.1 and suppose $`\tau=\tau(\mathcal{V})\ne 0`$. Then $`\tau`$ is a nowhere vanishing section of $`N_{C/Y}\otimes N_{\Delta/S}`$, so it is an isomorphism $`N_{C/Y}^\vee\to N_{\Delta/S}`$. Let

```math
\tau(e)\in H^1(C,T_C\otimes N_{\Delta/S})
```

be the image of $`e`$.

**Proposition 5.1.**  If $`\tau(\mathcal{V})\neq 0`$, then $`\partial(\iota\,\tau(e))=0`$ in $`H^2(S,T_S)`$.

*Proof.*  I construct a class in $`H^1(S,T_S(\Delta))`$ whose restriction to $`\Delta`$ is $`-\iota\,\tau(e)`$. This is enough, because $`\partial`$ kills restrictions of such classes.

*Comparing two deformations of $`S\setminus\Delta`$.* By Lemma 4.2 there is a deformation $`\mathcal{S}'`$ of $`S`$ over $`D_k`$ that extends $`\mathcal{S}_{k-1}`$. Over $`S\setminus\Delta`$, which is open in $`V`$, we have two deformations over $`D_k`$, namely $`\mathcal{V}|_{S\setminus\Delta}`$ and $`\mathcal{S}'|_{S\setminus\Delta}`$, and both restrict to $`\mathcal{S}_{k-1}|_{S\setminus\Delta}`$ over $`D_{k-1}`$.

Cover $`C`$ by finitely many open sets $`W_i\subset V`$ on which charts $`z_i,u_i,x_i,h_i`$ as in Proposition 3.1 exist, and put $`M_i=W_i\cap S`$. Choose the $`W_i`$ so small that $`(z_i,x_i)`$ maps $`M_i`$ isomorphically onto a polydisc, with $`\Delta\cap M_i=\{x_i=0\}`$. Write $`M_i^\circ=M_i\setminus\Delta`$. On $`\mathcal{V}|_{M_i^\circ}`$ the function $`x_i`$ is invertible, so $`u_i=t^kh_i(z_i)/x_i`$, and $`(z_i,x_i)`$ are coordinates that identify $`\mathcal{V}|_{M_i^\circ}`$ with $`M_i^\circ\times D_k`$. On $`\mathcal{S}'|_{M_i}`$ choose functions $`\tilde z_i,\tilde x_i`$ that lift the restrictions of $`z_i,x_i`$ to $`\mathcal{S}_{k-1}|_{M_i}`$; this is possible since $`M_i`$ is Stein. They are coordinates on $`\mathcal{S}'|_{M_i}`$. Let

```math
\theta_i:\mathcal{V}|_{M_i^\circ}\to\mathcal{S}'|_{M_i^\circ}
```

be the isomorphism with $`\theta_i^*\tilde z_i=z_i`$ and $`\theta_i^*\tilde x_i=x_i`$. It is the identity on $`\mathcal{S}_{k-1}`$. Finally cover $`S\setminus\Delta`$ by polydiscs $`M_a`$, and on each choose an isomorphism $`\theta_a:\mathcal{V}|_{M_a}\to\mathcal{S}'|_{M_a}`$ that is the identity on $`\mathcal{S}_{k-1}`$.

For any two indices, $`\theta_i^*`$ and $`\theta_j^*`$ agree modulo $`t^k`$, so $`\theta_i^*-\theta_j^*=t^k\kappa_{ij}`$ for a holomorphic vector field $`\kappa_{ij}`$ on $`M_i\cap M_j\setminus\Delta`$. Clearly $`\kappa_{ij}+\kappa_{jl}=\kappa_{il}`$ for all indices $`i,j,l`$. If one of the indices belongs to a set $`M_a`$, then $`M_i\cap M_j`$ does not meet $`\Delta`$.

*The pole of $`\kappa_{ij}`$.* Let $`M_i,M_j`$ be two of the sets that cover $`\Delta`$, and work near a point of $`\Delta\cap M_i\cap M_j`$. By (3.1) we can write, on $`\mathcal{V}`$,

```math
z_j=P(z_i,x_i,t)+u_i\,\beta(z_i,u_i,t),\qquad x_j=Q(z_i,x_i,t)+u_i\,\gamma(z_i,u_i,t),
```

with $`P`$ and $`Q`$ holomorphic. On $`\mathcal{S}'`$ we have $`\tilde z_j=P'(\tilde z_i,\tilde x_i,t)`$ and $`\tilde x_j=Q'(\tilde z_i,\tilde x_i,t)`$ with $`P',Q'`$ holomorphic, and $`P'\equiv P`$, $`Q'\equiv Q`$ modulo $`t^k`$, because $`\mathcal{S}_{k-1}`$ is defined by $`u_i=0`$. Now insert $`u_i=t^kh_i/x_i`$. Since $`t\,u_i=0`$ and $`u_i^2=0`$ over $`M_i^\circ`$, we get

```math
t^k\kappa_{ij}(z_j)=\theta_i^*\tilde z_j-\theta_j^*\tilde z_j=P'(z_i,x_i,t)-z_j=t^k\Bigl(\text{holomorphic}-\frac{h_i\,\beta_{ij}}{x_i}\Bigr),
```

where $`\beta_{ij}(z_i)=\beta(z_i,0,0)`$. In the same way $`\kappa_{ij}(x_j)`$ equals a holomorphic function minus $`h_i\gamma(z_i,0,0)/x_i`$. But on $`Y\subset V`$ the function $`x_j`$ is zero, so $`\gamma(z_i,u_i,0)=0`$ and $`\kappa_{ij}(x_j)`$ is holomorphic. Hence $`\kappa_{ij}`$ is a section of $`T_S(\Delta)`$ over $`M_i\cap M_j`$. Its polar part is

```math
-\,h_i\,\beta_{ij}\,\partial_{z_j}\otimes\frac{1}{x_i}\ \in\ T_\Delta\otimes\mathcal{O}_S(\Delta)|_\Delta , \tag{5.1}
```

where $`\partial_{z_j}`$ is the vector field with $`\partial_{z_j}(z_j)=1`$ and $`\partial_{z_j}(x_j)=0`$; along $`\Delta=\{x_j=0\}`$ it is tangent to $`\Delta`$. So $`(\kappa_{ij})`$ is a Čech cocycle that defines a class in $`H^1(S,T_S(\Delta))`$, and its restriction to $`\Delta`$ is the cocycle (5.1).

*Comparison with $`e`$.* On $`W_i\cap Y`$ the functions $`z_i,u_i`$ are coordinates, and near $`C`$ we have $`z_j=P(z_i,0,0)+u_i\beta(z_i,u_i,0)`$. So along $`C`$

```math
\partial_{u_i}=\beta_{ij}\,\partial_{z_j}+\alpha_{ij}\,\partial_{u_j}
```

for some function $`\alpha_{ij}`$. Let $`s_i:N_{C/Y}\to T_Y|_C`$ be the local splitting of (2.2) with $`s_i([\partial_{u_i}])=\partial_{u_i}`$. Then $`(s_i-s_j)([\partial_{u_i}])=\beta_{ij}\partial_{z_j}`$, so $`e`$ is represented by the cocycle $`\beta_{ij}\,\partial_{z_j}\otimes[\partial_{u_i}]^\vee`$. The isomorphism $`\tau=h_i[\partial_{u_i}]\otimes[\partial_{x_i}]`$ sends $`[\partial_{u_i}]^\vee`$ to $`h_i[\partial_{x_i}]`$, which is $`h_i/x_i`$ in $`\mathcal{O}_S(\Delta)|_\Delta`$. Thus (5.1) represents $`-\iota\,\tau(e)`$.  ∎

**Remark 5.2.**  When the total space $`\mathcal{X}`$ of a smoothing is itself smooth, the class in the proof has a familiar meaning. In that case $`N_{S/\mathcal{X}}\cong\mathcal{O}_S(-\Delta)`$, and $`k=1`$. If $`\mathcal{S}'`$ is the trivial deformation $`S\times D_1`$, the class is, up to sign, the extension class of $`0\to T_S\to T_{\mathcal{X}}|_S\to\mathcal{O}_S(-\Delta)\to 0`$. Another choice of $`\mathcal{S}'`$ changes it by the image of an element of $`H^1(S,T_S)`$, which does not affect the restriction to $`\Delta`$. Along $`\Delta`$ this sequence contains (2.2), which forces the restriction to be $`\iota\,\tau(e)`$. The proof above shows that the same thing happens at every order $`k`$, without any smoothness of $`\mathcal{X}`$.

## 6. What the obstruction means

In this section $`K_Y|_C`$ is trivial, so $`N_{C/Y}\cong K`$ and $`e\in H^1(C,K^{-2})`$.

**Lemma 6.1.**  Let $`G\in H^0(C,K)`$. If $`G\cdot e=0`$ in $`H^1(C,K^{-1})`$, then $`G`$ is the image of a section of $`\Omega^1_Y|_C`$.

*Proof.*  View $`G`$ as a map $`T_C\to\mathcal{O}_C`$. Then $`G\cdot e\in\mathrm{Ext}^1(N_{C/Y},\mathcal{O}_C)\cong H^1(C,K^{-1})`$ is the obstruction to extending $`G`$ to a map $`T_Y|_C\to\mathcal{O}_C`$. Such a map is a section of $`\Omega^1_Y|_C`$.  ∎

**Proposition 6.2.**  Let $`\tau:N_{C/Y}^\vee\to N_{\Delta/S}`$ be any isomorphism, and suppose $`\partial(\iota\,\tau(e))=0`$. Then $`e\cdot F\cdot G=0`$ in $`H^1(C,K)`$ for all $`F\in H^0(C,K^2)`$ and $`G\in H^0(C,K)`$. Consequently $`H^0(C,\Omega^1_Y|_C)\to H^0(C,K)`$ is surjective.

*Proof.*  Both bundles are isomorphic to $`K^{-1}`$, so $`\tau`$ is unique up to a non-zero constant. Given $`F`$ and $`G`$, define

```math
\psi: T_S=\mathrm{pr}_1^*T_C\oplus\mathrm{pr}_2^*T_C\to\omega_S=\mathrm{pr}_1^*K\otimes\mathrm{pr}_2^*K,\qquad \psi(v_1,v_2)=F(v_1)\otimes G,
```

where $`F(v_1)`$ is the contraction of $`F\in H^0(C,K^2)`$ with $`v_1`$. It induces a map from the sequence $`0\to T_S\to T_S(\Delta)\to T_S(\Delta)|_\Delta\to 0`$ to the residue sequence

```math
0\to\omega_S\to\omega_S(\Delta)\xrightarrow{\ \mathrm{Res}\ }\omega_\Delta\to 0 .
```

Let $`\partial':H^1(\Delta,\omega_\Delta)\to H^2(S,\omega_S)`$ be the connecting map of the second sequence. By naturality

```math
\partial'\bigl(\psi_*\iota\,\tau(e)\bigr)=\psi_*\,\partial(\iota\,\tau(e))=0 . \tag{6.1}
```

Let $`z`$ be a local coordinate on $`C`$, let $`a_1,a_2`$ be the corresponding coordinates on $`S`$, and let $`x=a_1-a_2`$. The tangent vector $`\partial_z`$ of $`\Delta`$ is $`(\partial_{a_1},\partial_{a_2})`$. Writing $`F=F(z)\,dz^2`$ and $`G=G(z)\,dz`$, we find that $`\psi`$ followed by the residue sends $`\partial_z\otimes\frac1x`$ to

```math
\mathrm{Res}\,\frac{F(a_1)G(a_2)\,da_1\wedge da_2}{a_1-a_2}=\pm F(z)G(z)\,dz .
```

So $`\psi_*\iota\,\tau(e)=c\,(e\cdot F\cdot G)`$ in $`H^1(C,K)`$ with a constant $`c\ne 0`$.

The map $`\partial'`$ is injective. Indeed the sequence

```math
H^1(\Delta,\omega_\Delta)\xrightarrow{\ \partial'\ }H^2(S,\omega_S)\to H^2(S,\omega_S(\Delta))
```

is exact, and $`H^2(S,\omega_S(\Delta))`$ is dual to $`H^0(S,\mathcal{O}_S(-\Delta))=0`$. So $`\partial'`$ is a surjective map between one-dimensional spaces, hence an isomorphism. By (6.1), $`e\cdot F\cdot G=0`$.

Now fix $`G`$. By Serre duality $`H^1(C,K^{-1})`$ is dual to $`H^0(C,K^2)`$, and $`G\cdot e`$ pairs to zero with every $`F`$. So $`G\cdot e=0`$, and Lemma 6.1 applies.  ∎

**Lemma 6.3.**  If $`g\ge 3`$, the multiplication map $`H^0(C,K)\otimes H^0(C,K^2)\to H^0(C,K^3)`$ is surjective.

*Proof.*  If $`C`$ is not hyperelliptic, this follows from Noether's theorem that the canonical ring is generated in degree one [1, p. 117]. If $`C`$ is hyperelliptic with equation $`y^2=f(s)`$, let $`P_d`$ be the space of polynomials in $`s`$ of degree at most $`d`$, with $`P_d=0`$ for $`d<0`$. Then $`K`$ is the pull-back of $`\mathcal{O}(g-1)`$ from the projective line, and

```math
H^0(C,K^m)=P_{m(g-1)}\oplus P_{m(g-1)-g-1}\,y .
```

So $`H^0(K)=P_{g-1}`$ and $`H^0(K^2)=P_{2g-2}\oplus P_{g-3}\,y`$. Since $`g\ge 3`$, the products span $`P_{3g-3}\oplus P_{2g-4}\,y=H^0(K^3)`$.  ∎

**Corollary 6.4.**  If $`g\ge 3`$ and $`\partial(\iota\,\tau(e))=0`$, then $`e=0`$.

*Proof.*  By Proposition 6.2 and Lemma 6.3, $`e`$ pairs to zero with all of $`H^0(C,K^3)`$, which is the dual of $`H^1(C,K^{-2})`$.  ∎

## 7. Proofs of the main results

*Proof of Theorem 1.2.* Let $`\mathcal{V}`$ be a flat deformation of $`V=V_Y`$ over $`D_k`$ that is not locally trivial, with $`k`$ as small as possible. Then $`k\ge 1`$, and the restriction of $`\mathcal{V}`$ to $`D_{k-1}`$ is locally trivial. So $`\tau(\mathcal{V})`$ is defined, and it is not zero by Proposition 3.1(iii). As explained after that proposition, $`K_Y|_C`$ is trivial and $`\tau(\mathcal{V})`$ vanishes nowhere. This is (i). By Proposition 5.1, $`\partial(\iota\,\tau(e))=0`$. Now (ii) is Proposition 6.2 and (iii) is Corollary 6.4.

It remains to treat families over a disc.

**Lemma 7.1.**  Let $`f:\mathcal{X}\to B`$ be a flat holomorphic map from a complex space to a disc, with $`f^{-1}(0)=V`$. If the restriction of $`\mathcal{X}`$ to $`D_k`$ is locally trivial for every $`k`$, then near every $`p\in C`$ the map $`f`$ is isomorphic to the projection $`(V,p)\times B\to B`$. In particular $`f^{-1}(t)`$ is singular for all $`t`$ close to $`0`$.

*Proof.*  Since $`V`$ is a hypersurface germ in $`\mathbb{C}^3`$ at $`p`$, the germ of $`\mathcal{X}`$ at $`p`$ is a hypersurface $`\{\Phi(z,u,x,t)=0\}`$ in $`\mathbb{C}^3\times B`$. After a choice of coordinates, and after multiplying $`\Phi`$ by a unit, we have $`\Phi(z,u,x,0)=ux`$. For fixed $`(z,t)`$ near $`0`$, the function $`\Phi`$ has a non-degenerate critical point in $`(u,x)`$. By the Morse lemma with parameters [6] we can change the coordinates $`u,x`$, depending on $`z`$ and $`t`$ and keeping $`z`$ and $`t`$ fixed, so that

```math
\Phi=ux-\varphi(z,t),\qquad \varphi(z,0)=0 .
```

Here $`-\varphi(z,t)`$ is the critical value of $`\Phi`$ for fixed $`(z,t)`$, so it is zero for $`t=0`$. Suppose $`\varphi\neq 0`$ and write $`\varphi=t^kc(z)+O(t^{k+1})`$ with $`k\ge 1`$ and $`c\neq 0`$. The restriction $`\mathcal{V}`$ of $`\mathcal{X}`$ to $`D_k`$ is given near $`p`$ by $`ux=t^kc(z)`$. Since $`\mathcal{V}`$ and its restriction to $`D_{k-1}`$ are locally trivial, $`\tau(\mathcal{V})=0`$ by Proposition 3.1(iii). On the other hand, $`\tau(\mathcal{V})`$ is given near $`p`$ by $`c`$, which is not zero. This contradiction shows $`\varphi=0`$, so $`\mathcal{X}=\{ux=0\}\times B`$ near $`p`$. In particular the fibres $`f^{-1}(t)`$ with $`t`$ close to $`0`$ have singular points near $`p`$.  ∎

So a family over a disc with central fibre $`V_Y`$ and smooth general fibre restricts to a deformation over some $`D_k`$ that is not locally trivial. This proves Theorem 1.2. ∎

*Proof of Theorem 1.1.* The canonical bundle of $`A`$ is trivial, so Theorem 1.2 applies to $`Y=A`$. The bundle $`\Omega^1_A|_C`$ is trivial of rank $`2`$, so $`h^0(C,\Omega^1_A|_C)=2`$. Since $`h^0(C,K)=g\ge 3`$, condition (ii) fails. This proves (a). Part (b) follows from (a) and Lemma 7.1, and (c) follows from (b). ∎

*Proof of Corollary 1.3.* Since $`K_Y`$ is trivial, $`\Omega^1_Y\cong T_Y`$, and $`H^1(Y,\Omega^1_Y(-mH))`$ is dual to $`H^1(Y,T_Y(mH))`$, which is zero for large $`m`$ by Serre vanishing. Let $`C\in|mH|`$ be smooth. It is connected because $`H`$ is ample, and $`2g-2=C^2>0`$, so $`g\ge 2`$. The exact sequence

```math
H^0(Y,\Omega^1_Y)\to H^0(C,\Omega^1_Y|_C)\to H^1(Y,\Omega^1_Y(-mH))=0
```

and $`H^0(Y,\Omega^1_Y)=0`$ give $`H^0(C,\Omega^1_Y|_C)=0`$. But $`H^0(C,K)\neq 0`$, so condition (ii) of Theorem 1.2 fails. ∎

## 8. An explicit example in genus 3

For $`g=3`$ the obstruction can be computed by hand. Let $`C\subset\mathbb{P}^2`$ be a smooth quartic with an equation

```math
f=x^4+x^2\,q(y,z)+r(y,z)=0 , \tag{8.1}
```

for example the Fermat quartic $`x^4+y^4+z^4=0`$. Let $`\sigma(x:y:z)=(-x:y:z)`$. The point $`(1:0:0)`$ is not on $`C`$, so $`\sigma`$ has exactly four fixed points on $`C`$, the points with $`x=0`$. By the Hurwitz formula $`E=C/\sigma`$ is an elliptic curve. Let $`\pi:C\to E`$ be the quotient map and put

```math
A=J(C)/\pi^*J(E).
```

This is an abelian surface. Fix $`p_0\in C`$ and let $`j:C\to A`$ be the map that sends $`p`$ to the class of $`p-p_0`$. Recall that $`H^0(C,K^m)`$ is the space of forms of degree $`m`$ in $`x,y,z`$ for $`m\le 3`$.

**Proposition 8.1.**  Let $`C`$, $`A`$ and $`j`$ be as above.

**(i)** The $`1`$-forms on $`C`$ that come from $`A`$ are those given by the linear forms in $`y`$ and $`z`$.

**(ii)** The map $`j`$ is an embedding.

**(iii)** Let $`e`$ be the extension class (2.2) of $`C\subset A`$, and take $`F=x^2\in H^0(C,K^2)`$ and $`G=x\in H^0(C,K)`$. Then $`e\cdot F\cdot G\ne 0`$ in $`H^1(C,K)`$.

So the conclusion of Proposition 6.2 fails for $`C\subset A`$. By Proposition 5.1 and the argument of Section 7, $`A\cup_C(C\times C)`$ is not smoothable.

*Proof.*  (i) In the chart $`z=1`$ the form attached to a linear form $`\ell`$ is $`\ell\,dx/f_y`$. Since $`f`$ is even in $`x`$, the form attached to $`x`$ is invariant under $`\sigma`$, and those attached to $`y`$ and $`z`$ change sign. The $`1`$-forms on $`A`$ are the $`1`$-forms on $`J(C)`$ that vanish on $`\pi^*J(E)`$. On $`C`$ these are the forms whose trace to $`E`$ is zero, that is, the anti-invariant ones.

(ii) The differential of $`j`$ is injective at every point, because $`y`$ and $`z`$ have no common zero on $`C`$. So it is enough to show that $`j`$ is injective. Suppose $`p\neq p'`$ and $`j(p)=j(p')`$. Every element of $`J(E)`$ has the form $`b'-b`$ with $`b,b'\in E`$, so there are $`b,b'`$ with

```math
p+\pi^*b\sim p'+\pi^*b' .
```

If the two divisors are equal, then $`p`$ occurs in $`\pi^*b'`$ and $`p'`$ in $`\pi^*b`$. So $`\pi^*b'=p+\sigma p`$ and $`\pi^*b=p'+\sigma p'`$, and equality gives $`\sigma p=\sigma p'`$, a contradiction. If they are not equal, then $`D=p+\pi^*b`$ has degree $`3`$ and $`h^0(D)\ge 2`$, so $`h^0(K-D)\ge 1`$ by Riemann–Roch. Hence $`K-D\sim s`$ for a point $`s\in C`$. A point on $`C`$ is determined by its linear equivalence class, so $`D+s`$ and $`p'+\pi^*b'+s`$ are both cut out on $`C`$ by lines. A line that contains the divisor $`\pi^*b`$ passes through $`(1:0:0)`$. This is clear if $`\pi^*b`$ consists of two points, and at a fixed point of $`\sigma`$ it holds because $`f_x=0`$ there. The lines through $`(1:0:0)`$ cut out divisors of the form $`\pi^*(b+c)`$, as (8.1) is an equation in $`x^2`$. So $`p+s=\pi^*c`$ for some $`c\in E`$, and $`s=\sigma p`$. In the same way $`s=\sigma p'`$, a contradiction.

(iii) By (i) the map $`\Omega^1_A|_C\to K`$ is the surjection $`(y,z):\mathcal{O}_C^2\to K`$, with kernel $`N_{C/A}^\vee\cong K^{-1}`$. This is the dual of (2.2). Tensoring with $`K^2`$ gives the exact sequence

```math
H^0(C,K^2)^{\oplus 2}\xrightarrow{\ (y,z)\ }H^0(C,K^3)\xrightarrow{\ \pm e\ }H^1(C,K).
```

So $`e\cdot x^3=0`$ would mean that $`x^3=ya+zb`$ with quadratic forms $`a`$ and $`b`$. This is impossible, because the right side vanishes at $`(1:0:0)`$.  ∎

**Remark 8.2 (The same class as a residue).**  The sets $`\{y\ne 0\}`$ and $`\{z\neq 0\}`$ cover $`C`$, and on their intersection $`e`$ is represented, up to sign, by $`1/(yz)`$. So for the Fermat quartic the trace of $`e\cdot F\cdot G`$ is, up to sign, the sum of the residues of the form attached to $`x^3/(yz)`$ at the four points with $`y=0`$. In the chart $`z=1`$ we have $`dx/f_y=-dy/f_x`$, and the sum is

```math
\sum_{x^4=-1}\mathrm{Res}_{y=0}\Bigl(-\frac{x^3}{4x^3}\,\frac{dy}{y}\Bigr)=-4\cdot\frac14=-1 .
```

## 9. Remarks

**Remark 9.1 (Genus $`2`$).**  The proof shows exactly where $`g\ge 3`$ is needed for $`Y=A`$. If $`g=2`$, the restriction map $`H^0(A,\Omega^1_A)\to H^0(C,K)`$ is an isomorphism, since a $`1`$-form that vanishes on $`C`$ would force $`C`$ to be an elliptic curve. So every $`G`$ extends to $`T_A|_C`$, and $`G\cdot e=0`$ for all $`G`$. The dual of $`H^2(S,T_S)`$ is

```math
H^0(S,\Omega^1_S\otimes\omega_S)=H^0(K^2)\otimes H^0(K)\ \oplus\ H^0(K)\otimes H^0(K^2),
```

which is spanned by the maps $`\psi`$ from Proposition 6.2 and their mirror images under exchanging the two factors. All of them vanish on $`\partial(\iota\,\tau(e))`$, so $`\partial(\iota\,\tau(e))=0`$ for $`g=2`$. This agrees with Schoen's theorem that $`V`$ is smoothable in genus $`2`$.

**Remark 9.2 (A smoothable case in every genus).**  Theorem 1.2 is not empty for $`g\ge 3`$. Let $`S=C\times C`$ and blow up $`\Delta\times\{0\}`$ in $`S\times B`$, where $`B`$ is a disc. The fibres over $`t\ne 0`$ are isomorphic to $`S`$, and the fibre over $`0`$ is $`Y\cup_C S`$, where $`Y=\mathbb{P}(T_C\oplus\mathcal{O}_C)`$ is the exceptional divisor and $`C\subset Y`$ is the section with normal bundle $`N_{\Delta/S}^{-1}=K_C`$. So $`Y\cup_C(C\times C)`$ is smoothable. The three conditions hold: $`K_Y|_C`$ is trivial by adjunction, and the differential of the ruling $`Y\to C`$ gives a map $`T_Y|_C\to T_C`$ that splits the normal bundle sequence.

**Remark 9.3 (The condition on K3 surfaces).**  The splitting in Theorem 1.2(iii) also occurs on K3 surfaces. Suppose $`K_Y`$ is trivial and $`C`$ is a component of the fixed locus of an involution of $`Y`$. Then $`T_Y|_C`$ is the direct sum of the two eigenbundles, which are $`T_C`$ and a copy of $`N_{C/Y}`$, so the sequence splits. An example is the double cover $`Y`$ of the projective plane branched along a smooth sextic, where $`Y`$ is a K3 surface and $`C`$ is the ramification curve, of genus $`10`$. For this pair my obstruction vanishes, and Theorem 1.2 says nothing about smoothability. In particular Corollary 1.3 cannot be extended to all curves on K3 surfaces by this argument.

**Remark 9.4 (First order).**  Let $`Y=A`$ and $`g\ge 3`$. For $`k=1`$, Theorem 1.1(a) says that the generator of $`H^0(T^1_V)=\mathbb{C}`$ does not lift to $`\mathrm{Ext}^1(\Omega_V,\mathcal{O}_V)`$. Equivalently, its image under the map $`H^0(T^1_V)\to H^2(V,\Theta_V)`$, where $`\Theta_V`$ is the sheaf of derivations of $`\mathcal{O}_V`$, is not zero. So $`V`$ is a $`d`$-semistable surface whose smoothing is already obstructed at first order.

**Remark 9.5 (Larger bases).**  Theorem 1.1 also covers proper flat families $`\mathcal{X}\to B`$ over a reduced irreducible base of any dimension. The set of points of $`B`$ with singular fibre is a closed analytic subset. Let $`0\in B`$ be a point with fibre $`V`$. If some fibres near $`0`$ were smooth, there would be a holomorphic disc through $`0`$ whose other points have smooth fibres, and this is excluded by Theorem 1.1(b).

**Remark 9.6 (Examples).**  Pairs $`(A,C)`$ with $`g\ge 3`$ exist for every $`g`$: on a general abelian surface with a polarisation $`L`$ of type $`(1,g-1)`$, the general member of $`|L|`$ is a smooth connected curve of genus $`g`$; see [2] and [3, Ch. 10]. For $`g=3`$ these are the bielliptic genus $`3`$ curves studied by Barth [2]; the curves of Section 8 are of this kind.

**Remark 9.7 (The surfaces in genus $`3`$).**  In [4, Remark 2.7] the authors describe the interesting properties that a smoothing of $`V`$ would have for $`g=3`$. Theorem 1.1 shows that no such surface can be obtained by smoothing $`V`$. It does not say that surfaces with these properties do not exist.

**Question 9.8.**  Can the surfaces envisaged in [4, Remark 2.7] for $`g=3`$ be obtained from a different degeneration?

**Question 9.9.**  Is $`Y\cup_C(C\times C)`$ smoothable for the double plane of Remark 9.3?

## References

1. E. Arbarello, M. Cornalba, P. A. Griffiths, J. Harris, *Geometry of algebraic curves*, Vol. I, Grundlehren Math. Wiss. 267, Springer, 1985.
2. W. Barth, *Abelian surfaces with $`(1,2)`$-polarization*, in: Algebraic Geometry, Sendai, 1985, Adv. Stud. Pure Math. 10, North-Holland, 1987, 41–84.
3. Ch. Birkenhake, H. Lange, *Complex abelian varieties*, 2nd ed., Grundlehren Math. Wiss. 302, Springer, 2004.
4. C. Ciliberto, M. Mendes Lopes, X. Roulleau, *On Schoen surfaces*, Comment. Math. Helv. 90 (2015), 59–74; arXiv:1303.1750.
5. R. Friedman, *Global smoothings of varieties with normal crossings*, Ann. of Math. (2) 118 (1983), 75–114.
6. G.-M. Greuel, C. Lossen, E. Shustin, *Introduction to singularities and deformations*, Springer Monographs in Mathematics, Springer, 2007.
7. C. Schoen, *A family of surfaces constructed from genus $`2`$ curves*, Internat. J. Math. 18 (2007), 585–612.
