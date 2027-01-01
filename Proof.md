# Proof of directional cocoercivity for four unit vectors

Let $X_1,\dots,X_4$ be unit vectors in a real Euclidean space with zero in their convex hull. Write $W=\sum X_i/2$, $\rho=\|W\|$, and assume $X_i\ne tW$ throughout $0\le t\le1$. We prove
$$\left\|\sum_i (X_i-tW)/\|X_i-tW\|-2(1-t)W\right\|^2\le 4t^2\rho^2.$$
To see the equivalence, let $U(t)$ denote the sum of unit directions on the left. Noncollision gives $\nabla F(tv)=-U(t)$ and $\nabla F(0)=-v$. Thus $\delta(t)=v-U(t)$ and the displayed bound reads $\|\delta(t)-tv\|^2\le\|tv\|^2$. Expanding and cancelling gives precisely $\|\delta(t)\|^2\le 2\langle\delta(t),tv\rangle$.

## Geometry and a scalar margin

If $\sum\alpha_i X_i=0$ with convex weights, the triangle inequality gives $\alpha_i\le1/2$. Thus $\beta_i=1/2-\alpha_i$ are also convex weights bounded by $1/2$, with mean vector $W$. Hence $\rho\le1$, and equality would give $\sum\beta_i\|X_i-W\|^2=0$, contradicting noncollision. The case $\rho=0$ is immediate. Work with $0<t<1$ and take limits at both ends.

Use any scale $h>0$. Put $d_i=h\|X_i-tW\|$, sorted as $x\le y\le z\le w$, and define
$$K=\tfrac14\sum d_i^2,\quad L=h^2t\rho^2,\quad A=h^2-K=(1-t)L,\quad F=h^2-L,\quad E=F-A=K-L,\quad C=AF/L.$$
Thus $\sum\beta_i d_i^2=E$, and
$$\ell=A+(x^2+y^2)/2\le F\le H=K-\max\{(h-x)^2,(w-h)^2\}.$$
Indeed $|d_i-h|\le ht\rho=\sqrt{K-F}$. In particular $w<2h$. Let $D=xyzw$, and put $a_i=h/d_i,\ S=\sum a_i,\ T=\sum 1/a_i$. Define
$$2J=D\{4t^3\rho^2-4+(1-t)[(S-2)(T-(F/h^2)S+2A/h^2)+(F/h^2)\sum a_i^2]\}.$$

The scaled Gram matrix of $Y_i=X_i-W$, with entries $th^2\langle Y_i,Y_j\rangle$, has diagonal $d_i^2-C$. Opposite edges have equal entries by expansion using $2W=\sum X_i$ and equal norms. Write $c_j$ for the three matching entries. Their sum is $-(E-C)$ by summing the Gram matrix. Its kernel contains $\beta$. At most one $c_j$ is positive. Otherwise the two positive matchings form all cross edges of a bipartition into two pairs. The two weighted vector sums on the parts are negatives, so their inner product cannot be positive. If one part has zero weight, dot the other part's zero sum with any vector from the first, again a contradiction.

For a matching $j$, write $B_{ij}=d_i d_{j(i)}$ with $j(i)$ the partner. Multiplying the desired right side minus left side by $tD/2$ gives, for every $i$,
$$J-\sum_j c_j(B_{ij}+D/B_{ij}).$$
To check, expand $\|\sum a_iY_i+(1-t)(S-2)W\|^2$ using $2th^2\langle Y_i,W\rangle=E-d_i^2$.

Choose the positive matching, or any if none. Denote its two products by $p,q$, in either order. Put $P=\min(p,q)$. Its Gram entry is at most $P-C$ by Cauchy and $(uv-C)^2-(u^2-C)(v^2-C)=C(u-v)^2$. With $\lambda_i=\beta_i d_i/\sum\beta_i d_i$, the kernel equation gives
$$\sum_i\lambda_i\sum_j c_j/B_{ij}=-1+C\sum_i\lambda_i/d_i^2.$$
For $0\le G\le\sqrt D$ put $R_G(B)=(B-G)^2/B$. Expand $B+D/B=2G+(D-G^2)/B+R_G(B)$. Dropping the nonpositive entries' penalties gives the lower bound on the margin
$$J+2(E-C)G+(D-G^2)(1-CV)-(P-C)\sum_i\lambda_i R_G(B_i),\tag{1}$$
where $B_i$ denotes the chosen edge product at $i$, and $V\ge\sum\beta_i/d_i\,/\,\sum\beta_i d_i$.

For $G=2D/(p+q)$, $R_G(B_i)=B_i(p-q)^2/(p+q)^2$. Since $(P-C)B_i\le D-Cq$, it suffices to prove
$$Y=J+2(E-C)G+C(D-G^2)(1/p-V)\ge0.\tag{2}$$

## A comparison for the second choice of G

Only for $p=xy,\ q=zw,\ F<2D/(p+q)$ will we also use $G=F$. Here $D>F^2>E^2$. Define
$$H_i^0=E^2+D(1-2E/K)-pR_E(B_i).$$
We first show $\sum\lambda_i H_i^0\ge0$.

In this paragraph alone divide lengths by $\sqrt E$, denote the first pair by $x,z$ and the second by $y,w$, each sorted internally, and write $p=xz,\ q=yw,\ k=(x^2+z^2+y^2+w^2)/4=K/E>1$. We have $x\le1$, $p\le q$. After division by the original $E^2$ and multiplication by $k/p$, the two row values are
$$U=2k-p-q+(q-p)(k-1),\qquad V_0=2(k-q)+(q-p)k/(pq).$$
For a length $d$ in either pair its value is at least $2(k-1)(1-d^2)$ by the square identities in WeberProof.lean, endpoint_small and endpoint_large (exchange partners as needed). We need the bound $2(k-1)x(1/d-d)$, whose $\lambda$ mean is zero. For $d\le1$ it follows since $x\le d$. For $d>1$ it holds if the value is nonnegative, and $U\ge0$ by AM-GM.

If $V_0<0$, then $w\ge y>1$ and $q>k$. It suffices to check $d=y$. Write $X=x/y,\ Z=z/y,\ W'=w/y,\ N=k/y^2,\ T'=y^2$. We have $0<X\le1,\ X\le Z,\ 1\le W'<4,\ Z<7/4$ from $4N=X^2+Z^2+1+W'^2<4W'$. The required inequality becomes
$$NX T'^2-[W'+X-N(1-X)]T'+X+(W'-XZ)N/(2XZW')\ge0.$$
Its negative discriminant multiplied by $ZW'$ is
$$4NX^2 ZW'+2(W'-XZ)N^2-ZW'[W'+X-N(1-X)]^2.$$
verify_disc.py checks 16 times this expression by clearing denominators with nonnegative parameters $a,b,c$. For $Z\le1$ use $X=1/(1+a+b), Z=(1+a)/(1+a+b)$, otherwise $X=1/(1+a), Z=1+3b/(4+4b)$. Use $W'=1+2c/(1+c)$ or $3+c/(1+c)$. All coefficients are nonnegative, in the second Z range and first W range after removing $16(24b-160c^2)^2+128b^2c(24-23c)^2$. This proves the comparison.

Return to the original scale. Put $\gamma=(1-C/p)(D-F^2)/(D-E^2)\ge0$. Subtract $\gamma\sum\lambda_i H_i^0$ from (1). The result is independent of the pair weights since $(p-C)(R_F(p)-R_F(q))=\gamma p(R_E(p)-R_E(q))$. Thus it suffices to check
$$Y_F=J+2(E-C)F+(D-F^2)(1-CV)-(p-C)R_F(p)-\gamma[E^2+D(1-2E/K)-pR_E(p)]\ge0.\tag{3}$$

## Coordinates for the finite checks

Start with $x=1,\ y=1+2i,\ z=1+2J_0,\ w=1+2n$, and $h=1+n+\delta$. Write $a=A$ in this scale, $d=i+i^2+J_0+J_0^2$. Then $(1+2\delta)n=a+d-2\delta-\delta^2$. We change scale once more below. All letters denoting squared quantities scale quadratically. Use
$$F=(\ell+rH)/(1+r),\qquad r\ge0.$$
If $F=H>\ell$, use the leading coefficient or limit as $r\to\infty$. In (3) the strict switch inequality persists near this limit whenever needed. At switch equality (2) follows directly from its nonnegative certificate with the switch term zero, including at infinity by the degree check below. If $H=\ell$, take $r=0$.

In all scripts the variable named t is an auxiliary parameter $s$, distinct from the original time. Put $b=1+r,\ M=p+q$. For each bound $V=U_1/V_1$ below the polynomial checked for (2) is
$$\mathcal P=2h^2 L b^2 V_1 M^2 Y.$$
For (3) it is $\mathcal Q=2h^2 L b^5 V_1 p K(D-E^2)Y_F/A$. These factors are positive where used. The independent expansion in audit.py uses $T_d=\sum d_i,\ Z_d=\sum D/d_i,\ S_d=\sum_{i<j}d_i d_j$ and
$$2h^2LJ=4D((L-A)^2-h^2 L)+A[(hZ_d-2D)(hT_d+2A)+2hFZ_d-2h^2FS_d].$$
This follows by cancelling the $Z_d^2$ terms in the definition of $J$.

### Case I. $\delta\le0$

Here $-\delta<1/2$ since $w<2h$. Set $-\delta=s/(2+2s)$, $J_0=i+j$, and multiply all lengths by $4(1+s)$. This gives negpoly.py. Use
$$U_1=b(x^2+xw+w^2-E),\qquad V_1=bxw(E+xw).$$
This bound follows from the chords of $1/\sqrt u$ and $\sqrt u$ on $[x^2,w^2]$ with mean $E$ (or the Lean chord lemma). The equal-length case gives equality.

For $p=xz$ or $yz$, paired with the complementary product, $\mathcal P$ has nonnegative coefficients. For $p=xy$ put $g=b(MF-2D)$. When $g\ge0$, greedy.py subtracts a polynomial with nonnegative coefficients times $g$ leaving nonnegative coefficients. The multiplier has degree one in $r$, so this also proves the nonnegativity of the cubic coefficient at infinity.

For the remaining case there is a single certificate on the whole orthant. Write
$$U=2^{32}(r^5j^4(1+2j)^{10}+a^7),\quad V_*=64(a^2+j^2)(1+r)^3(1+s)^3.$$
The polynomial
$$\mathcal Q + U g + V_*\mathcal P$$
has 343,200 nonzero coefficients, all positive. This is verified both by WeberMixProof.lean and by verifyneg.py. If $\mathcal P<0$, the previous certificate gives $g<0$. Since $U,V_*$ are nonnegative, $\mathcal Q\ge0$. Thus (3) applies. The same argument at infinity uses the degree-six coefficient of this combined certificate and the cubic coefficient of $\mathcal P$. The Python checker additionally retains the earlier independent verification by threshold shifts and bounding on a box.

### Case II. $\delta=s>0$

Before rescaling, $z^2+w^2\ge2h^2+2(K-F)\ge2h^2+2(h-1)^2$, using $x^2+y^2\le2E$. Hence $z^2\ge1+4s(1+2n+s)\ge(1+2s)^2$. Write $J_0=j+s$ with $j\ge0$. Multiply lengths by $B=1+2s$. Now
$$x=B,\quad y=B(1+2i),\quad z=B(1+2j+2s),\quad w=1+2(a+i+i^2+j(1+j+2s)),\quad h=(w+B^2)/2.$$
Here $A=B^2 a,\ H=2xh-x^2-A$. Four nonnegative polynomials are
$$S_0=(H-\ell)/(2B),\quad O=w-z,\quad j+s-i,\quad j+j^2-2s^2=(S_0+sO)/B.$$
Write $T_0=i+j+a+s$.

For $p=xz$ or $yz$, use $U_1=1,V_1=xy$ since each $\beta_i\le1/2$ bounds the numerator of the ratio by $(1/x+1/y)/2$ and the denominator below by $(x+y)/2$. verifypos.py checks each of the three coefficients in $r$ of $(1+T_0)\mathcal P/((1+2i)B^7)$.

It remains to consider $p=xy$, only when its matching entry $c$ is strictly positive, since otherwise a different matching can be chosen if none is positive. Here use
$$U_1=b(2w^2-F+\ell),\qquad V_1=2bxyw^2.$$
Indeed $g_0(d)=d-xy/d$ has $g_0(x)+g_0(y)=0$ and $g_0(d)-g_0(y)\ge(d^2-y^2)/(2w)$ for $d\ge y$. Also $g_0(y)-g_0(x)=2(y-x)\ge(y^2-x^2)/(2w)$. Comparing the weights with half on each of $x,y$ gives $\sum\beta_i g_0(d_i)\ge(F-\ell)/(2w)$, and $\sum\beta_i d_i\le w$.

Put $f=\mathcal P/(bywB^6)$, a quadratic in $r$, and $R=wM/2$. The coefficients of degrees one and two of $(1+T_0)f$ are certified nonnegative everywhere in this case. The constant divided by $R$ is certified nonnegative for $T_0\ge1$. This also takes care of $F=H>\ell$ by the leading term.

**The final geometric constraint.** Set $u=F-\ell,\ e=E-x^2,\ Z=z^2-y^2,\ \sigma=x^2-C+c>0,\ \eta=\beta_3+\beta_4$. Adding rows one and two of the Gram kernel equation gives
$$\eta(E-C+c)=\beta_1(x^2-C+c)+\beta_2(y^2-C+c)\ge(1-\eta)\sigma.$$
Thus $\eta(e+2\sigma)\ge\sigma$. Since $\beta_1\le1/2$, $u\ge\eta Z$, giving $ue\ge\sigma(Z-2u)$. Moreover
$$L(x^2-C)=(xh-x^2-A)^2+(x^2+A)(H-F).$$
If $H>F$, use $u=r(H-F)$ to conclude $rLe\ge(x^2+A)(Z-2u)$, trivially also when $Z-2u\le0$. When $H=\ell$ we have $\eta>0$ and $Z=0$, so the same conclusion holds. Consequently the polynomial
$$Q_*=\frac{b^2}{B}[rL(E-x^2)-(x^2+A)(z^2-y^2-2u)]$$
is nonnegative at every remaining point.

For $T_0\le1$, inner.py verifies
$$v=N B(1+T_0)(1+r) f-m R Q_*\ge0.$$
Here $N>0$ is the denominator from geosos.json and $m$ is its tenth multiplier, with nonnegative coefficients. The constant certificate uses the signed generator $[r^0]Q_*/B$ for $(1+T_0)[r^0]f/R$. Moving this term to the left and multiplying by $BR$ gives exactly $[r^0]v$ after clearing $N$. The remaining coefficients of $v$ are verified by sostail1 through sostail3 using $1-T_0$ in place of the signed generator. In particular no sign is assumed for any individual coefficient of $Q_*$. This proves $f\ge0$ and closes the last case.

## Reproduction

Use Python with the packages in requirements.txt and run `python check.py`. Each JSON witness consists of a positive integer denominator and lists of monomials for multipliers. Each row gives the exponents in $i,j,a,s,r$ and a nonnegative integer coefficient. The checker subtracts their products with the listed generators from the denominator times the target and checks every residual coefficient. Apart from the explicitly moved term above, generators are nonnegative by the case constraints, their products, or squares. No LP solver or floating point tolerance is involved. The negative-branch and discriminant checks generate their certificates directly.


## Lean verification

The supplied Lake configuration pins Lean 4.36.0 and the Mathlib revision from Formal Conjectures. For a new environment with Elan and Git installed, run these commands in the unpacked directory.

```
lake exe cache get
lake env python build_lean.py
```

The proof was checked in the existing Lean 4.36.0 Mathlib environment of a Formal Conjectures checkout. From that checkout run `lake env python /path/to/four-point-weber-lean4/build_lean.py`. The script discovers the dependency order, runs Lean sequentially, and writes intermediate objects into a local .lean-build directory. Use `--plan` to inspect the order without compiling. Some large certificate modules take several minutes each and can use over 12 GB of memory. The Lean sources contain the necessary exact data. They do not invoke an external solver or the Python verifier.

| Component | Main declarations |
| --- | --- |
| Geometry | WeberVector proves vector_margin. WeberWeights proves complementary_weights, weight_moment, strict_radius, moment_gap and exclude_positive_cross. |
| Scalar bounds | WeberProof proves harmonic_reduction, comparison_reduction, ratio_chord, ratio_sharp and geometric_constraint. |
| Endpoint comparison | WeberEndpoint checks the four discriminant certificates. WeberSlope and WeberPhysical give endpoint_weighted and endpoint_physical. |
| Polynomial verification | WeberPack checks the digit mask with explicit coefficient and no-borrow bounds. WeberBridge proves soundness of the exponent encoding and polynomial operations. WeberHorner verifies nonnegative multipliers. |
| First region | WeberFirst proves first_full, including the mixed certificate for the switch to the endpoint comparison. |
| Second region | WeberSecond proves second_two for xz and yz. WeberSharpCase proves sharp_case for xy under the geometric constraint. |
| Conversion | WeberScale, WeberAlt, WeberConvert and WeberNumerator relate the scaled polynomials to the margin. WeberCoordinates proves the changes of variable. |
| Scalar assembly | WeberRows, WeberLimit, WeberModel, WeberRegion and WeberRealize combine the bounds in all cases and remove the choice of scale. |
| Return to vectors | WeberGram, WeberLink and WeberSorted derive the scalar hypotheses and recover the norm inequality. WeberFull sorts the vectors and handles zero sum and both endpoints. WeberDirectional specializes the result to Euclidean space. |

The final axiom report should list only `propext`, `Classical.choice` and `Quot.sound`. The proof has not undergone independent peer review.
