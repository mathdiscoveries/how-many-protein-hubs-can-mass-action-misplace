# Proof of the quadratic allocation law

The quadratic scale has a precedent in the strong-binding self-assembly model of D'Orsogna, Lakatos and Chou, [Stochastic self-assembly of incommensurate clusters](https://arxiv.org/abs/1111.4612). We prove the bounds below directly for the allocation problem, allowing arbitrary mixtures and arbitrarily small conditioning probabilities.

The main difficulty is that a feasible exact total can be extremely unlikely even at the mean. We use two reductions.

* When the standard deviation is large, we separate a sum with controlled local probabilities on a lattice from a remainder that selects the required residue. A reversal of loops bounds the influence of residue selection without any lower bound on its probability.
* At smaller standard deviations, comparing two samples reduces the question to fair bits. Many distinct weights give local probability estimates directly. With few distinct weights we work on the slice of group counts and show that excessive bias would allow a probability-increasing translation.

All implied constants in \(\lesssim\) and \(O(\cdot)\) are absolute. The few choices of large constants below are made once, independently of the system. Write \(\|u\|\) for distance to the nearest integer and use natural logarithms.

We first consider finitely many independent Bernoulli variables \(B_i\) with parameters \(p_i\), integer weights \(1\le w_i\le r\), and a fixed subset \(J\) of the indices. Put
\[
 S=\sum_i w_i B_i,\quad T=\sum_{i\in J}w_i B_i,\quad
 v_i=p_i(1-p_i),\quad \sigma^2=\sum_i w_i^2 v_i .
\]
Our first goal is a uniform bound of order \(r^2\) on the absolute bias \(|\mathbb E[T\mid S=m]-\mathbb E T|\) at a feasible integer total \(m\) within \(r\) of the mean. Here feasible means having positive probability. The proof for large \(\sigma\) will also allow us to bound the number of variables needed in the proof for fair coins.

## 1. Conditioning on a congruence

Let \(g\ge1\) be an integer and \(D=\{S\equiv a\bmod g\}\) have positive probability, with \(a\) an integer. For \(U=\sum_i u_i B_i\) with \(|u_i|\le r\),
\[
 |\mathbb E[U\mid D]-\mathbb E U|\le 2gr. \tag{1}
\]
Take a first sample conditioned on \(D\) and an independent unrestricted second sample. Given the unordered pair of bits at every coordinate, the assignments at the unequal pairs are uniform over the choices consistent with \(D\). Indeed swapping the two bits leaves the product of the unrestricted probabilities unchanged. Write \(\epsilon_i\) for the first bit minus the second on the unequal pairs. With \(P\) the sum of the two weighted totals, the only restriction is
\(\sum \epsilon_i w_i\equiv 2a-P\bmod 2g\).

Permute the unequal labels uniformly at random. The ordered signed steps give a path from zero on the residues modulo \(2g\), with reward \(\epsilon_i u_i\) per step. At its starting vertex take the entire segment up to the last visit to that vertex, possibly empty. Set it aside, keep the next step if any, and repeat on the suffix starting at the vertex just reached. There are at most \(2g-1\) kept steps since each departure is final. For the segment set aside at any specified stage, reverse its order and negate its steps, carrying the labels along. This preserves the endpoints and the set of vertices visited in the segment. It preserves all previous last departures and the segment's own last visit, so it is an involution at that stage (use the identity if the stage is absent). It preserves uniform probability and reverses that segment's reward. Thus only the kept steps contribute in expectation, proving (1).

We also need an absolute moment. If \(\sum_i v_i\le Lr^2\) for an absolute \(L\) and \(g\le r\), then
\[
 \mathbb E[|U-\mathbb E U|\mid D]\lesssim_L r^2. \tag{2}
\]
Indeed exponential weighting by \(\exp(sU)\) preserves the product structure and changes each variance by a factor at most \(\exp(|s|r)\), by the Bernoulli formula (constant bits stay constant). The derivative of the logarithm of the conditional moment generating function of \(U-\mathbb E U\) is the tilted conditional mean minus the original mean. Its absolute value is at most \(2gr+|s|eLr^4\) for \(|s|\le r^{-2}\), by (1) and integration of the unrestricted tilted variance of \(U\). Integrating to both endpoints and using \( |z|\le e^z+e^{-z}\) proves (2).

## 2. Fourier estimates for a sum on one lattice

In this section use \(R\ge1\) for an integer bound on weights in place of \(r\), with the preceding notation \(S,T,\sigma\) for this list, and \(\sigma>0\). For \(-1/2\le\theta<1/2\) define
\[
 F(\theta)=\sum_i v_i\|w_i\theta\|^2,\qquad
 \phi(\theta)=\mathbb E e^{2\pi \mathrm{i}\theta(S-\mathbb E S)} .
\]
We write \(\mathrm{i}=\sqrt{-1}\) in Fourier factors. From \(1-4v_i\sin^2(\pi w_i\theta)\) for the squared modulus of one factor, \(|\phi|\le e^{-8F}\). Omitting one factor costs at most a constant in this bound, since each summand of \(F\) is at most \(1/16\).

Remove the linear regression on the total by putting
\[
 \lambda=\sigma^{-2}\sum_{i\in J}w_i^2v_i,\quad
 u_i=w_i(1_{i\in J}-\lambda),\qquad
 U=\sum_i u_i(B_i-p_i).
\]
Then \(\sum_i u_i w_i v_i=0\) and \(0\le\lambda\le1\). We claim
\[
 \left|\mathbb E[U e^{2\pi \mathrm{i}\theta(S-\mathbb E S)}]\right|
       \lesssim R^2 F(\theta)e^{-8F(\theta)}. \tag{3}
\]
Choose a weight \(d\) with \(\|d\theta\|/d\le \sqrt{F(\theta)}/\sigma\) by weighted averaging with weights \(w_i^2v_i\). Take the nearest fraction with denominator \(d\) (either in a tie), reduce it to \(b/q\), and write \(\eta=\theta-b/q\). Thus \(\sigma^2\eta^2\le F(\theta)\), \(q\le R\), and \(F(b/q)\le4F(\theta)\). With \(z_i=e^{2\pi \mathrm{i} w_i\theta}\), \(h_i=1-p_i+p_i z_i\), the uncentered exponential expectation with multiplier \(U\) is
\(\sum_i u_i v_i(z_i-1)\prod_{j\ne i}h_j\). We can subtract \(2\pi \mathrm{i} w_i\eta h_i\) from each \(z_i-1\) here by orthogonality. The remaining difference \(z_i-1-2\pi\mathrm{i}w_i\eta h_i\) has modulus at most
\[
 C_1\big(\|w_i b/q\|+(w_i\eta)^2\big)
\]
for an absolute \(C_1\). For \(|w_i\eta|\le1\) this follows by expanding \(e^{2\pi \mathrm{i} w_i\eta}\) to first order and bounding \(|h_i-1|\le |z_i-1|\), and for larger arguments by the triangle inequality. Since \(\|w_i b/q\|\le q\|w_i b/q\|^2\), summing proves (3). When \(|\theta|\le1/(2R)\), take \(b/q=0\) directly to obtain the stronger bound \(O(R F e^{-8F})\), with \(F=\sigma^2\theta^2\).

We record the contribution of this central interval to Fourier inversion at an integer \(s\). Uniformly in \(s\), as \(\sigma/R\to\infty\), it is
\[
 \int_{|\theta|\le1/(2R)} e^{-2\pi \mathrm{i}\theta(s-\mathbb E S)}\phi(\theta)\,d\theta
 = \frac{1}{\sqrt{2\pi}\sigma}
       e^{-(s-\mathbb E S)^2/(2\sigma^2)}+o(1/\sigma). \tag{4}
\]
Indeed at \(\theta=y/\sigma\) for bounded \(y\), each centered factor is
\(1-2\pi^2 y^2 w_i^2v_i/\sigma^2+O(|y|^3 w_i^3 v_i/\sigma^3)\)
by Taylor's inequality and the third absolute moment bound. The summed remainders are \(O(|y|^3R/\sigma)\), and the largest quadratic term tends to zero. Taking products gives convergence to \(e^{-2\pi^2y^2}\) uniformly on bounded intervals. The bound \(e^{-8y^2}\) controls both tails after extending the central integrand by zero. This gives convergence in integral of the absolute difference and hence (4) by the Gaussian Fourier integral. All Fourier inversions here follow by integrating the exponentials at integer frequencies.

### A sufficient spread condition

Fix a sufficiently large absolute \(K\ge1\). Suppose
\[
 \sigma\ge K R^2,\qquad
 V_q:=\sum_{q\nmid w_i}v_i\ \ge K R q
       \quad(2\le q\le R). \tag{5}
\]
We show that for integers \(s\),
\[
 \Pr(S=s)\lesssim 1/\sigma,\qquad
 \Pr(S=s)\gtrsim1/\sigma\ \text{if } |s-\mathbb E S|\le\sigma,\qquad
 |\mathbb E[U\,1_{\{S=s\}}]|\lesssim R^2/\sigma. \tag{6}
\]

Here is the counting argument needed to handle all the other Fourier peaks. For an integer \(1\le d\le R\) count fractions modulo one with denominator dividing \(d\) and \(F\le V\), for a real \(V\ge0\). There are at most \(C_2(1+V)^5\) with an absolute \(C_2\). In fact any nonzero reduced \(b/q\) in this set satisfies
\[
 KRq\le V_q\le V q^2,
\]
so \(V\ge K\) and \(q\ge KR/V\). Fix one such denominator \(Q\), if any. For another \(q\), their least common multiple \(\ell\) divides \(d\), so
\[
 KR\ell\le V_\ell\le V_q+V_Q\le 2 V R^2 .
\]
Thus both \(\ell/Q\) and \(\ell/q\) are integers at most \(2(V/K)^2\). Their ratio determines \(q/Q\), giving at most \(4(V/K)^4\) denominators. For each \(q\), draw a weight \(w_i\) among the nonmultiples with probabilities \(v_i/V_q\). For each eligible numerator \(b\), with probability at least \(1/2\),
\(\|w_i b/q\|\le\sqrt{2V/V_q}\). For a fixed such weight let \(h=\gcd(w_i,q)<q\). The residue \(w_i b\) modulo \(q\) is nonzero for reduced \(b/q\), and a multiple of \(h\). At most \(2q\sqrt{2V/V_q}/h\) such residues lie within the indicated distance of zero in units of \(1/q\), with at most \(h\) preimages each. Averaging bounds the numerator count by \(4q\sqrt{2V/V_q}\lesssim\sqrt V\). Including zero proves the count.

For real \(t>0\), draw \(d=w_i\) with probabilities \(w_i^2 v_i/\sigma^2\). At any \(\theta\) with \(F(\theta)\le t\), with probability at least \(3/4\) the distance to a fraction of denominator \(d\) is at most \(2\sqrt t/\sigma\). That fraction has \(F\le 10t\) by the squared triangle inequality. Integrating this covering probability and using the count for each \(d\) proves
\[
 \operatorname{meas}\{F\le t\}\lesssim (1+t)^6/\sigma .
\]
Also, outside the central interval, \(F\ge K/10\). Otherwise the same rounding would give only the zero fraction modulo one and distance at most \(2\sqrt{K/10}/\sigma<1/(2R)\) for large \(K\). Consequently the integral of \((1+F)e^{-8F}\) is \(O(1/\sigma)\), and its part outside the central interval is at most \(\varepsilon(K)/\sigma\) with \(\varepsilon(K)\to0\), by summing over integer bands \(j\le F<j+1\). Together with (3) and (4) these prove (6), choosing \(K\) once large enough for the errors to be less than half the Gaussian lower bound on the indicated range.

## 3. Large variance

We claim that for some absolute \(A\ge1\), if \(\sigma\ge A r^2\), then at any feasible integer \(m\) within \(r\) of \(\mathbb E S\),
\[
 |\mathbb E[T\mid S=m]-\mathbb E T|\lesssim r^2 . \tag{7}
\]
Start with all variables and \(g=1\). On the retained list divide the original weights by \(g\), and let \(R=\lfloor r/g\rfloor\). Whenever the second condition of (5) fails for a \(q\), remove the nonmultiples of \(q\) in these units and multiply \(g\) by \(q\). This stops since \(g\le r\) at every update and at least doubles. The total removed sum of bit variances is at most
\[
 \sum_{\text{updates}} K(r/g) q \le 2Kr^2,
\]
using the pre-update values of \(g\) and \(q\le r\). Thus the removed weighted variance is at most \(2Kr^4\). The retained sum \(S_c\) in original units has standard deviation \(\sigma_c\ge \sqrt{A^2-2K}\,r^2\). Choosing \(A\) sufficiently large ensures that (5) holds in the final units since \(\sigma_c/g\ge K R^2\).

Denote removed totals by \(S_e,T_e\) and retained subset sum by \(T_c\). Condition the removed variables on \(D=\{S_e\equiv m\bmod g\}\), feasible by hypothesis. By (2), their two mean absolute deviations about the original means are \(O(r^2)\), with constants depending only on the fixed \(K\). Set \(s=m-S_e\). Then \(\mathbb E[|s-\mathbb E S_c|\mid D]\lesssim r^2\), so increasing \(A\) if needed, at least half the conditional mass has \(|s-\mathbb E S_c|\le\sigma_c\). All these \(s\) are multiples of \(g\). From (6),
\[
 \mathbb E[\Pr(S_c=m-S_e\mid S_e)\mid D]\gtrsim g/\sigma_c ,
\]
and the inner probability is everywhere \(O(g/\sigma_c)\). Here and below the retained list is independent of the removed list. The last estimate in (6), rescaled back by \(g\), gives
\[
 \left|\mathbb E[(T_c-\mathbb E T_c)1_{\{S_c=s\}}]\right|
 \lesssim (r^2+|s-\mathbb E S_c|)g/\sigma_c
\]
at each such multiple, by adding back \(\lambda(s-\mathbb E S_c)\) times its probability. Averaging this estimate and the removed contribution \((T_e-\mathbb E T_e)\Pr(S_c=s)\) over the removed variables given \(D\), then dividing by the displayed lower bound, proves (7). The factor \(\Pr(D)\) cancels exactly.

## 4. Fair coins with many distinct weights

Next take all \(p_i=1/2\) and let \(n\) be the number of bits. We prove (7) for fair coins without a variance assumption, initially for \(|m-\mathbb E S|\le r\). By Section 3 we may suppose \(n\le4A^2 r^4\), since \(\sigma^2\ge n/4\). The empty list is immediate. All arguments with powers of \(r\) below apply for sufficiently large \(r\) with an absolute cutoff. For bounded \(r\) the bound \(nr\) on any bias under this restriction on \(n\) suffices.

Suppose there are at least \(r^{9/10}\) distinct weights. Use the same iterative removal and scaling as in Section 3, now removing the nonmultiples of any integer \(2\le q\le R\) if their **number** is at most \(r^{3/10}\). At most \(r^{3/10}\log_2 r\) bits are removed. In final units the number \(h\) of distinct retained weights satisfies
\[
 h\ge r^{9/10}/2,\quad R\le r,\quad
 \sigma_*^2\ge \tfrac14\sum_{j=1}^h j^2\ge h^3/12 ,
\]
where \(\sigma_*\) is the retained standard deviation in these units.

For this list, outside \(|\theta|\le 1/(2R)\) we have \(F(\theta)>10\log r\). To prove this, suppose \(F\le t=10\log r\). At least half the \(h\) distinct weights \(d\) have \(\|d\theta\|\le\delta=\sqrt{8t/h}\). Two of them have positive gap at most \(4R/h\) by sorting. Approximating \(\theta\) using that gap and reducing gives \(\theta=b/q+\eta\) with \(q\le4R/h\), \(\gcd(b,q)=1\), and \(|\eta|\le2\delta\).
If \(R|\eta|\ge1/(2q)\), count the good integers \(d\) in \([1,R]\) by residue modulo \(q\). In each class \(db/q\) is constant modulo one and \(d\eta\) runs in steps of magnitude \(q|\eta|\) over length at most \(R|\eta|\). Hence the total count is at most
\[
 C_3 q(1+R|\eta|)\big(1+\delta/(q|\eta|)\big)
 \lesssim q+qR\delta+R\delta .
\]
Here \(C_3\) is absolute and we used \(1/|\eta|\le2qR\). This is \(o(h)\), since \(q\le 8r^{1/10}\) and \(\delta=O(r^{-9/20}\sqrt{\log r})\), a contradiction. Thus \(R|\eta|<1/(2q)\). If \(q\ge2\), every nonmultiple has \(\|d\theta\|\ge1/(2q)\), so there are at most \(16tq^2\le r^{3/10}\) such bits for large \(r\), contrary to termination. The case \(q=1\) places \(\theta\) in the central interval as claimed.

Consequently the outer integral of \(|\phi|\) is at most \(r^{-80}\), and that of the transform with multiplier \(U\) is \(O(R^2 r^{-40})\) by (3). As \(\sigma_*\le A r^3\), these estimates together with (4) and the central estimate following (3) give probability \(\gtrsim 1/\sigma_*\) at every integer within \(\sigma_*\) of the mean, and centered regression numerator \(O(R^2/\sigma_*)\). Thus the retained subset bias in original units is bounded by a constant times \(gR^2\) plus the absolute displacement of the retained total from its mean, whenever the displacement is at most \(g\sigma_*\) and the total is feasible.
For any removed configuration compatible with the total, the displacement is at most \(r+r^{13/10}\log_2 r=o(r^{27/20})\), hence below \(g\sigma_*\) for large \(r\). The removed subset itself deviates by at most \(r^{13/10}\log_2 r\). Since \(gR^2\le r^2\), averaging over configurations given the total proves (7) in this case.

## 5. Fair coins with few distinct weights

Continue with \(1\le n\le4A^2r^4\), \(|m-\mathbb E S|\le r\), and now fewer than \(r^{9/10}\) distinct weights. Group by weight and by membership in \(J\), obtaining \(k\le2r^{9/10}\) groups. In this section \(d_i\) is the weight and \(l_i\) the number of bits in group \(i\), \(1\le i\le k\). The centered success counts \(y_i\) have joint mass on the slice
\[
 \sum_i d_i y_i=m-\mathbb E S,\qquad
 y_i\in\{-l_i/2,-l_i/2+1,\ldots,l_i/2\}
\]
proportional to \(P(y)=\prod_i \binom{l_i}{l_i/2+y_i}\). Write \(\mathbb E_m,\Pr_m\) for expectation and probability given this slice, including auxiliary random choices specified below. We show
\[
 \sum_i d_i|\mathbb E_m y_i|\lesssim r^2 . \tag{8}
\]

**A cancellation fact.** In a list of signed integers of magnitudes between 1 and \(r\) with no nonempty zero-sum sublist, the smaller of the positive and negative absolute totals is at most \(2r^2\). Start at zero and, while both signs remain, take a step toward zero (either sign at zero). The visited integers are distinct in \([-r,r]\), so at most \(2r\) steps exhaust one sign. In particular, for any real vector \(v\) and \(D\ge1\), if there is no nonzero integer vector \(z\) satisfying
\[
 \sum_i d_i z_i=0,\qquad z_i v_i\ge0,\qquad |z_i|\le |v_i|/D, \tag{9}
\]
then
\[
 \sum_i d_i |v_i|\le \left|\sum_i d_i v_i\right|+2D(2r^2+kr).
 \tag{10}
\]
Apply the fact to \(\lfloor|v_i|/D\rfloor\) copies of \(\operatorname{sgn}(v_i)d_i\) and allow for rounding.

**Controlling the quadratic error.** We first prove
\[
 \mathbb E_m\sum_i d_i y_i^2/l_i\lesssim r^2 . \tag{11}
\]
For any \(y\), remove zero-sum sublists repeatedly from the list with \(v=y,D=1\) until none remains. The removed signed multiplicities form an integer vector \(z\) in the kernel of the weights. Put \(y'=y-z\). Each coordinate moves toward zero without crossing it, and \(\lfloor |y'_i|\rfloor\) gives exactly the remaining multiplicity. Thus (10) bounds \(\sum d_i|y'_i|\) by \(O(r^2)\). The logarithmic gain from reducing a centered absolute count \(a\ge1\) by one in a group of size \(l\) is
\[
 \log\frac{l/2+a}{l/2-a+1}\ge \frac{2a-1}{l},
\]
by \(-\log(1-u)\ge u\). Telescoping shows
\(\sum (y_i^2-(y'_i)^2)/l_i\le\log(\max P/P(y))\), with maximum on the slice. Its expected right side is at most the entropy of the conditional law and hence at most \(k\log(n+1)\) by Jensen's inequality. Using \(d_i\le r\), \((y'_i)^2/l_i\le |y'_i|\), and \(k\log(n+1)=O(r)\) proves (11).

**Separating the endpoints.** We will compare a distribution with its translate by \(z\) from (9). To make losses at the edge of the support small, reveal some coordinates randomly. Independently given \(y\), reveal \(y_i\) always if \(l_i<r^{1/20}\). For each larger group leave \(y_i\) hidden with probability
\[
 \rho_{l_i}(y_i)=\exp\!\left(-\frac{((|y_i|-l_i/8)_+)^2}{l_i}\right),
 \qquad u_+=\max(u,0),
\]
and otherwise reveal it. A record consists of the revealed indices and their values. We have
\[
 \mathbb E_m\sum_{\rm revealed} d_i|y_i|\lesssim r^2, \tag{12}
\]
since small groups cost at most \(kr\,r^{1/20}\), and otherwise a revealed coordinate has \(|y_i|>l_i/8\), so (11) applies. The probability that any hidden coordinate has \(|y_i|>l_i/4\) is at most \(k\exp(-r^{1/20}/64)\). Call this event \(E\). For a record of positive probability use \(\mathbb E_*,\Pr_*\) for its conditional law. Call the record good if \(\Pr_*(E)\le (n+1)^{-4}\). The probability of other records is at most \((n+1)^4 k\exp(-r^{1/20}/64)\). Even multiplied by \(rn\) this is \(O(r^2)\) since \(n\le4A^2r^4\).

**Translations on a good record.** Restrict the indices for now to hidden coordinates. Their law on the remaining slice is proportional to the product of
\(f_l(a)=\binom{l}{l/2+a}\rho_l(a)\) for \(l=l_i\). The following bounded function measures the logarithmic slope. For \(|a|\le l/4\) put
\[
 L_l(a)=\log\frac{l/2+a}{l/2-a+1}
           +\log \rho_l(a-1)-\log\rho_l(a),
\]
and put \(L_l(a)=0\) elsewhere. For all sufficiently large \(l\) and all allowed counts,
\[
 |L_l(a)|\le C_4,\qquad |l L_l(a)-4a|\le C_4(1+a^2/l). \tag{13}
\]
For \(|a|\le l/4\) and integers \(|b|\le l/16\),
\[
 \log\frac{f_l(a-b)}{f_l(a)}
       \ge bL_l(a)-C_4 b^2/l . \tag{14}
\]
Here \(C_4\) is absolute. Indeed the logarithm of the binomial ratio as a function of real \(a\) has derivative bounded by \(O(1/l)\) on \(|a|\le 3l/8\). On \(|a|\le l/4\), expanding the two logarithms about \(l/2\) gives \(4a/l+O(1/l+a^2/l^2)\). The log cutoff has derivative with Lipschitz constant \(2/l\), bounded in magnitude by \(2|a|/l\), and its unit difference vanishes for \(|a|\le l/8-1\). Elsewhere in the central range that difference is \(O(a^2/l^2+1/l)\). Outside the central range (13) follows from the definition by zero. Telescoping the unit differences, using their \(O(1/l)\) Lipschitz bound on the enlarged range before truncating, proves (14) for either sign of \(b\).

Define \(v_i=l_i\mathbb E_* L_{l_i}(y_i)\) on the hidden list. Choose a fixed absolute \(D\ge1\) with \(D>16C_4+1\). We claim that (9) is impossible for this vector once \(r\) is sufficiently large. Suppose such a \(z\) exists. Then \(|z_i|\le l_i/16\). On \(E^c\) the translation \(y\mapsto y-z\) is injective into the remaining slice with all coordinates in range. The expectation on \(E^c\) (with its indicator) of the translated mass divided by the original mass is therefore at most 1. Applying \(\exp(u)\ge1+u\) and (14) yields
\[
 \sum_i z_i \mathbb E_* L_{l_i}(y_i)
 \le C_4\sum_i z_i^2/l_i+(1+C_4 n)\Pr_*(E).
\]
In passing to full expectations we used \(\sum |z_i|\le n\) and (13). The left side is \(\sum_i z_i v_i/l_i\), at least \(D\sum_i z_i^2/l_i\). This is impossible for large \(r\), since the sum of squares with denominators is at least \(1/n\), \(n\ge r^{1/20}\) if a hidden group exists, and the record is good. This proves the claim.

By (10) and (13), on any good record,
\[
 \sum_{\rm hidden}d_i|\mathbb E_* y_i|
 \lesssim r^2+\left|\sum_{\rm hidden}d_i\mathbb E_*y_i\right|
                 +\mathbb E_*\sum_{\rm hidden}d_i y_i^2/l_i .
\]
Indeed replacing \(v_i\) by \(4\mathbb E_*y_i\) on both sides costs at most a constant times \(kr\) plus the quadratic term. The absolute total on the right is at most \(r+\sum_{\rm revealed}d_i|y_i|\) by the slice equation. This reasoning includes an empty hidden list. Average over records, bounding the exceptional ones trivially by \(rn\), use (11), (12), and apply the triangle inequality for conditional means. This proves (8) and completes (7) for fair coins.

## 6. From fair coins to general summands

For fair coins at **any** feasible displacement \(t=m-\mathbb E S\), we have
\[
 |\mathbb E[T\mid S=m]-\mathbb E T|\le |t|+C_5r^2 \tag{15}
\]
with a fixed absolute \(C_5\) from (7) for fair coins. Use induction on the list length, starting with the empty list and using (7) for \(|t|\le r\). Otherwise there is an index \(i\) for which
\(\Delta=w_i\mathbb E[B_i-1/2\mid S=m]\) has the strict sign of \(t\), since these terms sum to \(t\). Condition further on that bit. The displacement for the remaining list \(t'=t-w_i(B_i-1/2)\) has the same sign as \(t\), so its conditional mean absolute value is \(|t|-|\Delta|\). The induction bound averaged over that bit, plus at most \(|\Delta|\) for its own contribution to the subset bias, gives (15).

For arbitrary bit probabilities, at a feasible mean \(m=\mathbb E S\) the large variance case is covered by Section 3. Otherwise \(\sigma<A r^2\). Take independent samples, the first conditioned on \(S=m\) and the second unrestricted, and again reveal each unordered pair. As in Section 1 the orientations of the unequal pairs are uniform subject to the first total being \(m\). In particular they are fair bits conditioned on a weighted sum. The second total \(S'\) is determined by the unordered pairs since it equals the combined total minus \(m\). On the unequal pairs the first sample's displacement from the fair mean is \((m-S')/2\). The subset difference is twice its centered fair subset count. Applying (15) conditionally and then averaging proves
\[
 |\mathbb E[T\mid S=m]-\mathbb E T|
 \le \mathbb E|m-S'|+2C_5r^2\le (A+2C_5)r^2 .
\]

Now each independent \(Z_i\) in the statement has finite support. Its law is a finite mixture of laws on at most two of its values with its own mean unchanged. To see this, if at least three probabilities are positive, take a nonzero perturbation on three such entries with zero sum and zero first moment. Move in each direction to the first zero probability, and express the initial law as a convex combination of the endpoints. Recursion terminates. Mixing independently for each variable, every component has the same total and subset means. At a feasible mean the conditional law mixes the feasible components with weights proportional to their original weights times their conditioning probabilities. Each such component is a list of Bernoulli jumps of sizes at most \(r\) plus constants. The uniform bound therefore holds at the mean.

For other feasible totals \(m\) tilt the joint law by \(\exp(sS)\) with real \(s\). This leaves the conditional law at \(m\) unchanged. The tilted mean of the total is continuous, with derivative the tilted variance, and limits the minimum and maximum support values as \(s\) tends to the respective infinities. Each tilted individual mean is nondecreasing by independence and the same variance formula. For an interior total choose \(s\) to put the mean at \(m\). The subset mean changes by at most \(|m-\mathbb E S|\) by this monotonicity. At either extreme all variables must take their corresponding extreme values, giving the same bound directly. Constant or empty lists cause zero bias. This proves the general assertion.

## 7. Allocation and sharpness of the scale

For a polynomial in the question, its mean occupancy at \(x>0\) is \(xQ'_j(x)/Q_j(x)\), whose derivative with respect to \(\log x\) is the variance of a single occupancy by finite differentiation. Thus the mass balance left side is continuous strictly increasing from zero to infinity, giving the required unique \(x\). The conditioning event has positive probability by taking all occupancies zero and \(X=M\).

Replace \(X\) temporarily by a sum of \(L\) independent Bernoulli variables of parameter \(x/L\) for integers \(L>\max(x,M)\). The mean remains \(M\). The subset bound just proved applies to every union of partner types and the free group, with the latter taken as a whole if included. As \(L\to\infty\), the binomial probabilities at \(0,\ldots,M\) converge to the Poisson probabilities by the binomial formula. These finitely many probabilities determine the conditioning denominator and all conditional numerators because all counts are nonnegative. The positive limiting denominator gives the same bound in the required model. The mean differences sum to zero, so their half absolute sum equals their sum over the positive entries. This is bounded by \(Cr^2\) and by \(M\), since both mean vectors have nonnegative entries and total \(M\). Enlarge the universal constant to at least one. In fact each individual system has error strictly below \(M\), since the two nonnegative mean vectors overlap by at least \(\min(x,\mathbb E H)>0\) in the free coordinate.

For the lower bound first note two facts about realization. At a fixed \(x>0\), a positive law \((p_s)_{s=0}^d\) is realized by \(a_s=p_s/(p_0 x^s)\). Moreover at fixed \(x\) and positive conditioning denominator, both conditional and unconditional means are continuous in the finitely many occupancy probabilities, including at laws with zeros. We use only approximations preserving the total mean.

For \(r\ge2\), put \(n=\min(\lfloor\sqrt M\rfloor,r-1)\ge1\) and \(L=M-n^2\). First use a limiting system with \(L\) deterministic unit occupancies (omit this type if \(L=0\)). Use \(n\) copies each of two other types, with respective values \(0,n\) and \(0,n+1\). Fix \(0<p<1\) for the first full probability and set the second to
\[
 q=\frac{n^2(1-p)-x}{n(n+1)},\qquad 0<x<n^2(1-p).
\]
Both are in \((0,1)\) and the total mean is \(M\). The event of zero free hubs, all first copies full and all second copies empty has positive probability and the correct total.

For clarity, at each fixed \(p,x\) this limiting system can be approached within the admissible class as follows. Replace the deterministic copies by unit bits with success probability \(1-\epsilon\), and increase \(q\) by \(L\epsilon/[n(n+1)]\), for sufficiently small positive \(\epsilon\). For each of the two endpoint laws of degree \(d\) with current full probability \(u\), mix it with weight \(\epsilon\) of the binomial law of \(d\) trials of parameter \(u\). This preserves its mean and makes every entry positive. Realize the coefficients as above, and let \(\epsilon\downarrow0\) before varying \(x\).

Next send \(x\downarrow0\) at fixed \(p\). The event with all first copies full, all second copies empty and no free hubs has limiting probability \(p^n(1-n(1-p)/(n+1))^n>0\). Hence the conditional probability of any positive free count tends to zero. With no free hubs, the two full counts \(i,j\) satisfy \(ni+(n+1)j=n^2\). Reduction modulo \(n\) gives \(n\mid j\), and \(0\le j<n\) forces \(j=0,\ i=n\), including when \(n=1\). Thus the first type's conditional mean tends to \(n^2\), compared with its unconditional \(n^2p\). Its positive difference alone gives \(W(M,r)\ge n^2(1-p)\). Finally send \(p\downarrow0\). This proves the stronger lower bound, including equality at the stated squares. Since \(\lfloor\sqrt M\rfloor\ge \sqrt M/2\) and \(r-1\ge r/2\), it implies at least \(\min(M,r^2)/4\) here.

For \(r=1\), take \(M-1\) deterministic unit occupancies, omitted when zero, one further unit bit with probability \(1/2\), and \(x=1/2\). Given that the bit and the free count sum to one, the bit has success probability \(1/(1+x)=2/3\), a gain of \(1/6\). Replace the deterministic copies by bits with parameter \(1-\epsilon\) and raise the further bit's parameter by \((M-1)\epsilon\), taking sufficiently small positive \(\epsilon\) and then its limit zero. The same fixed-\(x\) realization and continuity apply. This proves the claimed absolute lower constant in all cases.

Finally, division by \(M\) bounds the worst fraction above and below by positive absolute multiples of \(\min(1,r^2/M)\). This gives exactly the asserted sequence criterion.
