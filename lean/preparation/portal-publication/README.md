# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Explicit Bernstein representation for the logarithmic derivative of a matrix gamma ratio

## Original statement

    Define the gamma ratio from equation (4.1).
    
    $$
    f_{m,n;\lambda,\alpha,\beta;\rho}(t) =
    \frac{\displaystyle\prod_{i=1}^{m}\Gamma(1+\alpha_i t)\,
          \displaystyle\prod_{j=1}^{n}\Gamma(1+\beta_j t)}
         {\left(\displaystyle\prod_{i=1}^{m}\prod_{j=1}^{n}\Gamma(1+\lambda_{ij}t)\right)^\rho},
    \qquad t>0.
    $$
    
    Show that the Bernstein coefficients are $a=b=0$ and that the representing measure on $(0,\infty)$ is $d\sigma(s)=K(s)\,ds$, where
    
    $$
    K(s) = \sum_{i=1}^{m}\frac{1}{e^{s/\alpha_i}-1}
           +\sum_{j=1}^{n}\frac{1}{e^{s/\beta_j}-1}
           -\rho\sum_{i=1}^{m}\sum_{j=1}^{n}\frac{1}{e^{s/\lambda_{ij}}-1},
    \qquad s>0.
    $$
    
    Prove that $K(s)\ge0$ for every $s>0$, that the following integral is finite,
    
    $$
    \int_{(0,\infty)}\min\{1,s\}\,d\sigma(s)<\infty.
    $$
    
    and that the following identity holds with a convergent integral for every $t>0$.
    
    $$
    \frac{d}{dt}\log f_{m,n;\lambda,\alpha,\beta;\rho}(t)
     = a+bt+\int_{(0,\infty)}(1-e^{-ts})\,d\sigma(s),
    \qquad t>0.
    $$

## Source or original work

    Qi, Li, Yu, Du, and Guo, A Ratio of Many Gamma Functions and Its Properties with Applications, 2019 preprint, page 8, Section 6.2.

## Definitions and assumptions

    Let $m,n$ be positive integers and let $\lambda$ be a real $m\times n$ matrix with the following entries and row and column sums.
    
    $$
    \lambda_{ij}>0\ (1\le i\le m,\ 1\le j\le n),\qquad
    \alpha_i=\sum_{j=1}^{n}\lambda_{ij},\qquad
    \beta_j=\sum_{i=1}^{m}\lambda_{ij}.
    $$
    
    Let $\rho\in\mathbb{R}$ and assume $\rho=2$, the Bernstein case in Theorem 4.1(2).
