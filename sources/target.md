# Quadratic dependence of hub allocation error on partner valency

Let \(M,r\) be positive integers. An admissible system has \(k\) partner types for some positive integer \(k\). For each integer \(1\le j\le k\), take a positive integer \(N_j\), an integer \(1\le d_j\le r\), and a polynomial in the real variable \(z\)
\[
 Q_j(z)=\sum_{s=0}^{d_j}a_{js}z^s
\]
with \(a_{j0}=1\) and finite positive real \(a_{js}\) for \(1\le s\le d_j\). Let \(x\) be the positive real solution, which exists and is unique, of the mass balance equation below and let \(b_j\) denote the predicted number of hubs bound to type \(j\), given by
\[
 x+\sum_{j=1}^k N_j x Q'_j(x)/Q_j(x)=M,
 \qquad b_j=N_j x Q'_j(x)/Q_j(x).
\]
Take independent random variables \(X\) with Poisson law of mean \(x\) and \(Y_{jt}\), for integers \(1\le t\le N_j\), with
\[
 \Pr(Y_{jt}=s)=a_{js} x^s/Q_j(x)\qquad (s=0,\ldots,d_j).
\]
Let \((H,C_1,\ldots,C_k)\) have the joint law of
\((X,\sum_t Y_{1t},\ldots,\sum_t Y_{kt})\) conditional on
\(X+\sum_{j,t}Y_{jt}=M\). Define \(W(M,r)\) to be the supremum over all admissible systems of
\[
 \tfrac12\left(|\mathbb E H-x|+\sum_{j=1}^k|\mathbb E C_j-b_j|\right).
\]

**Theorem.** There is a finite absolute real constant \(C\ge1\) such that for every pair \(M,r\),
\[
 \frac16\min\{M,r^2\}\le W(M,r)\le\min\{M,Cr^2\}.
\]
For \(r\ge2\) the lower bound can be replaced by
\(\min\{\lfloor\sqrt M\rfloor,r-1\}^2\). In particular \(W(n^2,r)=n^2\) for all positive integers \(n\) and all integers \(r\ge n+1\).
This value is a supremum that is not attained: every single admissible system has error strictly below \(M\).
For any sequence of positive integers \(r_M\) indexed by positive integers \(M\),
\(W(M,r_M)/M\to0\) as \(M\to\infty\) if and only if \(r_M/\sqrt M\to0\).

The same \(C\) can be taken to satisfy the following general conditioning bound. For each positive integer \(r\), let \(Z_i\), indexed by a finite set \(I\) (possibly empty), be independent integer-valued variables each supported in some interval of length at most \(r\). Put \(S=\sum_{i\in I} Z_i\). For every integer \(m\) with \(\Pr(S=m)>0\) and every subset \(J\subseteq I\), including the empty and full sets,
\[
 \left|\mathbb E\left[\sum_{i\in J}Z_i\,\middle|\, S=m\right]
             -\sum_{i\in J}\mathbb E Z_i\right|
 \le |m-\mathbb E S|+Cr^2.
\]
Empty sums are zero.
