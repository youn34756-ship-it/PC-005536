# Joint norm control of the optimal Rényi entanglement rate

## 1. Definitions and theorem

Let H = V tensor I be the extension of a Hermitian interaction V on A0 tensor B0 to A=A0 tensor A' and B=B0 tensor B'. All spaces are finite dimensional, and A', B' are arbitrary. Set d0=min(dim A0,dim B0). Use natural logarithms and hbar=1. For a vector phi, let J(phi) be its sum of Schmidt coefficients (equivalently, the nuclear norm of its amplitude matrix). Define

\[
\bar{\mathcal J}(V)=\sup_{A',B',\ \|x\|=\|y\|=1} J(H(x\otimes y)).
\]

For a normalized initial vector psi, evolve by psi(t)=exp(-itH)psi. Write rho_A(t)=Tr_B |psi(t)><psi(t)|. For finite alpha>0, alpha!=1, set E_alpha(t)=log(Tr rho_A(t)^alpha)/(1-alpha), with the continuous von Neumann convention at alpha=1. Also define E_infty(t)=-log ||rho_A(t)||. Let R_alpha(g,v,d) be the supremum of absolute right derivatives E'_alpha(0+) over all such systems, states and interactions satisfying

\[
\bar{\mathcal J}(V)\le g,\qquad \|V\|\le v,\qquad d_0\le d.
\]

**Theorem.** For g,v>0 and integer d>=2, define w=min(g,v), K=min(d,g/w), G=wK=min(g,dv). Then, for each fixed alpha in [1/2,infinity], all the right derivatives exist, and

\[
R_\alpha(g,v,d)=
\begin{cases}
\Theta_\alpha(wK^{|1-1/\alpha|}),& 1/2\le\alpha<\infty,\quad\alpha\ne1,\\
\Theta(w(1+\log K)),&\alpha=1,\\
\Theta(wK),&\alpha=\infty.
\end{cases}
\]

The implicit constants are independent of all three caps and all ancillary dimensions (for a fixed index). In particular, explicit upper bounds are 2G at either endpoint 1/2 or infinity, 2 alpha w K^{|1-1/alpha|}/|1-alpha| at other finite indices except 1, and 2e w(1+log K) at 1. For d=1 the rate is zero since every interaction is local. If g=0, the interaction annihilates all product inputs and hence vanishes; if v=0 it vanishes directly.

## 2. Two norm bounds and compression

Represent vectors as amplitude matrices in product orthonormal bases; denote their nuclear norm by J and Euclidean norm by ||.||_2 (the Frobenius norm). On any product input x tensor y of norm one, H produces a vector of Schmidt rank at most d0^2: expand V in a matrix-unit basis on the smaller interacting factor, V=sum_(i,j) E_ij tensor B_ij, and extend the two factors separately by identities on their ancillas. Every term maps a local product vector to a local product vector. The nuclear norm of the output is at most d0 times its Euclidean norm, and ||H||=||V||, so

\[
J(H(x\otimes y))\le \min(g,dv)=G.
\]

By Schmidt expansion and the triangle inequality, for an arbitrary vector phi, J(H phi)<=G J(phi). This is an induced nuclear-norm bound on the linear action of H in the amplitude-matrix space, independent of auxiliary dimensions. No estimate involving the total Schmidt rank of psi is imposed.

Let psi=sum_i lambda_i a_i tensor b_i, using only its strictly positive Schmidt coefficients, with sum_i lambda_i^2=1. Define the Hermitian compression M_ij=<a_i b_i|H|a_j b_j>. The vectors a_i tensor b_i form an orthonormal family, so the compression has Euclidean operator norm at most v. For fixed j choose phases c_i of modulus one so that c_i^* M_ij=|M_ij|. The amplitude matrix of sum_i c_i a_i tensor b_i has spectral norm one. The duality of nuclear and spectral norms (or its direct proof by applying Cauchy-Schwarz to each term of the output's Schmidt expansion) gives

\[
\sum_i |M_{ij}|\le J(H(a_j\otimes b_j))\le G.
\]

Hermiticity gives the same bound on the absolute row sums. The elementary Schur test now gives ||M||_(2->2)<=G: apply Cauchy-Schwarz with weights |M_ij| in each row, then sum using the column bounds. Combining with the v bound gives ||M||_(2->2)<=min(v,G)=w. Also ||M||_(1->1), ||M||_(infty->infty)<=G=wK.

## 3. Entropy derivatives, including zero eigenvalues

Here is a finite-dimensional argument that does not require choosing differentiable eigenvectors or nondegenerate eigenvalues. Write A(t) for the amplitude matrix of psi(t). It is analytic, A(t)=A(0)+tA'(0)+O(t^2), and rho(t)=A(t)A(t)^dagger. By the min-max characterization of eigenvalues, every eigenvalue initially zero is O(t^2): on ker A(0)^dagger, the quadratic form <u,rho(t)u>=||A(t)^dagger u||^2 is bounded by C t^2 ||u||^2. The dimension of this kernel is exactly the number of zero eigenvalues. All eigenvalues are nonnegative, and all ordered eigenvalues move by O(|t|) by the Hermitian min-max principle and ||rho(t)-rho(0)||=O(|t|).

For f(x)=x^alpha (alpha>1/2) or f(x)=-x log x (f(0)=0), choose a real polynomial P interpolating both f and f' at each distinct positive eigenvalue of rho(0), and P(0)=P'(0)=0. Existence follows by finite Hermite interpolation at distinct nodes. At each positive eigenvalue branch, f-P is O(t^2) by Taylor's theorem. At a branch originating from zero, f-P=o(t) because alpha>1/2 or because x log x is O(t^2 |log |t||) when 0<=x<=Ct^2. Thus Tr f(rho(t))-Tr P(rho(t))=o(|t|), and the traces agree at zero. For the polynomial, differentiating products and using cyclicity of trace gives the derivative Tr(P'(rho(0))rho'(0)). In a Schmidt basis this becomes sum over the strictly positive eigenvalues lambda_i^2 of f'(lambda_i^2) rho'_(ii)(0); the chosen polynomial derivative at zero is zero. This proves the formula even at rank-deficient states and repeated positive eigenvalues.

Direct differentiation of A(t), or of the partial trace in Schmidt bases, gives

\[
\rho'_{ii}(0)=2\lambda_i\operatorname{Im}\sum_j M_{ij}\lambda_j.
\]

Consequently, with Z_alpha=sum_i lambda_i^{2alpha},

\[
E'_\alpha(0)=\frac{2\alpha}{(1-\alpha) Z_\alpha}\operatorname{Im}\sum_{ij}\lambda_i^{2\alpha-1}M_{ij}\lambda_j
\quad (\alpha>1/2,\ \alpha\ne1,\ \alpha<\infty).
\]

The terms proportional to 1 in the von Neumann derivative vanish because Im(lambda^T M lambda)=0. Hence

\[
E'_1(0)=-4\operatorname{Im}\sum_{ij}\lambda_i\lambda_j M_{ij}\log\lambda_i.
\]

These are two-sided derivatives for the finite indices covered by this paragraph.

## 4. Complex interpolation

For any strictly positive real x_i with sum_i x_i^2=1, introduce the entire function

\[
F(z)=\sum_{ij} x_i^{1+z}M_{ij}x_j^{1-z},\qquad x_i^z=\exp(z\log x_i).
\]

At Re z=0, the factors are complex conjugate phase vectors of Euclidean norm one, giving |F(iy)|<=w. On Re z=1 the absolute sum is bounded by sum_i x_i^2 sum_j |M_ij|<=G; on Re z=-1 the column bound applies. The finite sum is bounded on each closed strip because the imaginary part contributes phases only. The Hadamard three-lines theorem on [0,1] and [-1,0] therefore yields

\[
|F(z)|\le w K^{|\operatorname{Re}z|},\qquad |\operatorname{Re}z|\le1.
\]

For finite alpha>1/2 other than 1, set x_i=lambda_i^alpha/sqrt(Z_alpha) and z=1-1/alpha. Then |z|<1 and F(z)=sum_ij lambda_i^{2alpha-1}M_ij lambda_j/Z_alpha. Section 3 yields the explicit bound

\[
|E'_\alpha(0)|\le\frac{2\alpha}{|1-\alpha|}w K^{|1-1/\alpha|}.
\]

For alpha=1 take x_i=lambda_i. Since M is Hermitian, Im F'(0)=2 Im sum_ij lambda_i lambda_j M_ij log lambda_i, and E'_1(0)=-2 Im F'(0). Choose r=1/(1+log K), in (0,1]. Cauchy's estimate on the circle of radius r gives

\[
|F'(0)|\le w K^r/r\le e w(1+\log K).
\]

Hence |E'_1(0)|<=2e w(1+log K).

## 5. Endpoints 1/2 and infinity

For any matrix norm N, t -> N(A(0)+t A'(0)) is convex and Lipschitz in t, so its finite right derivative exists. The O(t^2) remainder of A(t) changes N by O(t^2), so the same right derivative exists for N(A(t)). At alpha=1/2, E_(1/2)=2 log J(psi(t)); the triangle inequality and J(H psi)<=G J(psi) bound the absolute derivative of the logarithm by 2G, including rank-deficient states.

For alpha=infinity, E_infty=-2 log ||A(t)||_op. The linear map H on amplitude matrices is self-adjoint for the Hilbert-Schmidt inner product (because V is Hermitian). Dualizing its induced nuclear-norm bound in Section 2 gives an induced spectral-norm bound <=G. Explicitly, for every matrix B, ||H B||_op=sup_{J(C)<=1} |Tr(C^dagger H B)|=sup_{J(C)<=1} |Tr((H C)^dagger B)|<=G||B||_op. Therefore |E'_infty(0+)|<=2G by the same directional-derivative argument. Both logarithms are evaluated at strictly positive norm because psi is a unit vector.

## 6. Explicit matching lower bounds

Take an integer k>=1 such that 2k<=d and wk<=g. Use interacting spaces A0=B0=C^2 tensor C^k and ancillary spaces A'=B'=C^k. The first factor in each interacting space is a two-level flag. Define S_k by S_k |i>|j>=|j>|i>, the Hermitian unitary swap on the two interacting k-dimensional factors. On the two flags, define T=|11><00|+|00><11|, zero on |01>,|10>. With factors ordered by party, set V=w T tensor S_k. This is Hermitian and ||V||=w<=v. The smaller interacting dimension is 2k.

For arbitrary normalized local inputs x=|0>x_0+|1>x_1 and y=|0>y_0+|1>y_1, including arbitrary additional local ancillas, the output is a sum of two components from x_0 tensor y_0 and x_1 tensor y_1, with flags flipped. Each swap component has Schmidt rank <=k^2, hence nuclear norm <=k||x_j|| ||y_j||. Thus

\[
\bar{\mathcal J}(V)\le wk(\|x_0\|\|y_0\|+\|x_1\|\|y_1\|)\le wk.
\]

This bound is attained: take both flags zero and prepare a local normalized maximally entangled pair on each interacting k-factor and its local k-ancilla. Denote the resulting state P. It is a product across A|B. Define Q=(T tensor S_k tensor I)P. Both flags of Q equal one. Its k^2 equal positive Schmidt coefficients are 1/k, since in local bases its nonzero amplitudes are k^{-1}|j,i>_A |i,j>_B summed over i,j. Thus J(Q)=k, <P|Q>=0, and H P=w Q, H Q=w P. The SE strength is exactly wk.

Take psi_p=sqrt(1-p) P + i sqrt(p) Q, for 0<=p<=1. Its evolution remains in span{P,Q}, with coefficient of Q equal to i (sqrt(p)cos(wt)-sqrt(1-p)sin(wt)). Thus the instantaneous weight satisfies p'(0)=-2w sqrt(p(1-p)). Because the two states have disjoint local flag supports, the nonzero reduced eigenvalues are 1-p and k^2 copies of p/k^2 (omit zeros at the endpoints). The exact entropy is

\[
E_\alpha(p)=\frac{\log((1-p)^\alpha+k^{2(1-\alpha)}p^\alpha)}{1-\alpha}
\]

for finite alpha != 1, and E_1(p)=-(1-p)log(1-p)-p log p+2p log k. These formulas also hold along the two-state evolution with p replaced by p(t).

For finite alpha>1/2, alpha!=1, choose p/(1-p)=k^{2(\alpha-1)/\alpha}; the two summands in the logarithm coincide. Taking the derivative yields exactly

\[
|E'_\alpha(0)|=\frac{\alpha w}{|1-\alpha|}\left(k^{|1-1/\alpha|}-k^{-|1-1/\alpha|}\right).
\]

At alpha=1, p=1/2 gives |E'_1(0)|=2w log k. At alpha=1/2, start from P (p=0): for small positive t, J(psi(t))=cos(wt)+k sin(wt), hence E'_(1/2)(0+)=2wk. At alpha=infinity, take p=k^2/(1+k^2), so that the two distinct eigenvalue values coincide initially. For small positive t, p(t)<p and the largest eigenvalue is 1-p(t). Therefore |E'_infty(0+)|=2wk. This directly treats the right derivative at a degenerate largest eigenvalue.

To obtain the full cap dependence, choose k=floor(min(d/2,g/w)). For d>=2 and g/w>=1, k>=1 and k>=K/4. As K grows, the displayed lower bounds have exactly the asserted orders. For bounded K (e.g. 1<=K<16) use k=1 and p=1/4: the binary Rényi entropy has a strictly nonzero derivative at p=1/4 for every fixed finite alpha>0, including the von Neumann limit, and |p'| is a positive constant times w. The endpoint bounds already work with k=1. This gives uniform positive constants multiplying the asserted orders for all K>=1. The theorem follows.

## 7. Official crossover

For d>=3, g=log d and v=1 give w=1, K=log d. Therefore

\[
R_1(\log d,1,d)\le 2e(1+\log\log d)=o(\log d).
\]

For sufficiently large d, choosing k=floor(log d) is admissible (2k<=d), and the same construction gives R_1>=2 log floor(log d). Thus R_1=Theta(log log d), with uniformity over all finite local ancillas. In epsilon form, for any epsilon>0, take T=max(1,4e/epsilon) and an integer D>=max(3,exp(T^2)). For d>=D, x=log d>=T^2 and log x=2 log sqrt(x)<=2(sqrt(x)-1), so 2e(1+log x)<=4e sqrt(x)<=epsilon x. Section 3 establishes the required right derivative existence. This proves the analytic statement targeted by `PC005536.vonNeumann_crossover_sublogarithmic`; it does not constitute Lean verification.

## 8. Scope and reference

The result answers the asymptotically matching three-parameter question for every fixed index at or above one-half, including the optional infinite-index limit. It does not establish exact best numerical constants at all indices, a uniform-in-alpha asymptotic expansion, or the separate operator approximation and area-law open problems. The method is finite-dimensional complex interpolation of an explicitly controlled Schmidt compression together with a flag-assisted swap lower bound.

D. Kim et al., [arXiv:2509.12014v2](https://arxiv.org/html/2509.12014v2), Section III.3, V and X (first open problem), *Phys. Rev. X* 16, 041035 (2026), DOI [10.1103/8fcr-5tf4](https://doi.org/10.1103/8fcr-5tf4). The paper defines spectral strength, proves separate spectral bounds, and poses their unification. The standard tools used here (Schmidt decomposition, nuclear norm duality, finite Hermite interpolation, min-max, three-lines theorem and Cauchy's derivative estimate) have their usual finite-dimensional or complex-analysis meanings.