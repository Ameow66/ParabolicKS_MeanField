# Quantitative Propagation of Chaos for the Parabolic–Parabolic Keller–Segel System with an Algebraic Time Cutoff

**Authors:** Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN

Copyright © 2026 Jingyuan HU, Yueying YANG, Zhiwen ZHANG and Li CHEN.

If you use this Lean formalization in your research, please cite the version you used. [Citation metadata](CITATION.cff)

This Lean 4 project proves that a fully connected Brownian particle system approximates the parabolic–parabolic Keller–Segel equation when the shortest retained signal lag decreases as a power of the particle number. The estimate controls every particle over the whole observation interval. It covers both conventions for a particle's interaction with its own past.

## 1. The continuum model and the particle system

In dimension d ≥ 2, let ρ be the population density and c the chemical concentration. Both diffuse at unit rate. The constants χ > 0 and λ ≥ 0 are the chemotactic sensitivity and chemical degradation rate. On Euclidean space the equations are

$$
\partial_t \rho = \Delta \rho - \chi \nabla \cdot (\rho \nabla c),
\qquad
\partial_t c = \Delta c - \lambda c + \rho .
$$

Write ρ₀ and c₀ for the initial density and concentration. The heat kernel and its action by spatial convolution are

$$
G_t(x)=(4\pi t)^{-d/2}\exp(-|x|^2/(4t)).
$$

For t > 0, write Pₜ for convolution with this kernel and take P₀ to be the identity. The chemical present initially generates the drift

$$
b_{\mathrm{init}}(t,x)=\chi e^{-\lambda t}(P_t\nabla c_0)(x).
$$

Now take N ≥ 2 particles. Their initial positions ξᵢ are independent with density ρ₀. Their drivers Bᵢ are independent standard d-dimensional Brownian motions, independent of the initial positions. With time cutoff ε > 0, the signal from particle j at position x and time t is

$$
H_j^\varepsilon(t,x)=\chi\int_0^{\max(t-\varepsilon,0)}
e^{-\lambda(t-s)}\nabla G_{t-s}(x-X_j(s)) \mathrm{d}s .
$$

The receiver samples this field at its **current** position. The source position in the integrand is its position **at time s**. For the inclusive system take the source labels Jᵢ to be all N labels. For the exclusive system remove label i, leaving N − 1 labels. In each case the paths solve

$$
X_i(t)=\xi_i+\sqrt{2}B_i(t)+\int_0^t
\left(b_{\mathrm{init}}(s,X_i(s))+
\frac{1}{|J_i|}\sum_{j\in J_i} H_j^\varepsilon(s,X_i(s))\right)\mathrm{d}s .
$$

## 2. The mean-field comparison and Theorem 1.1

Fix T > 0. The continuum input is a nonnegative probability-density mild solution on [0,T]. Write b = χ∇c for its drift. Assume that the initial concentration has bounded weak derivatives through order two and that the density, drift and spatial Lipschitz constant of the drift satisfy a common bound independent of N.

$$
\begin{aligned}
c_0 &\in W^{2,\infty}(\mathbb R^d),\\
L_b(t)&=\sup_{x\ne y}\frac{|b(t,x)-b(t,y)|}{|x-y|},\\
\sup_{0\le t\le T}\bigl(\|\rho_t\|_\infty+\|b(t)\|_\infty+L_b(t)\bigr)&\le R_T .
\end{aligned}
$$

Each reference particle uses the full continuum signal, with the same initial position and Brownian motion as its particle counterpart.

$$
\bar X_i(t)=\xi_i+\sqrt{2}B_i(t)+\int_0^t b(s,\bar X_i(s))\mathrm{d}s .
$$

The reference paths are independent and identically distributed, and their common density at time t is ρₜ. Define the maximum path error, the time cutoff, and the convergence exponent by

$$
E_N=\max_{1\le i\le N}\sup_{0\le t\le T}|X_i(t)-\bar X_i(t)|.
$$

$$
\begin{aligned}
\varepsilon_N&=N^{-\beta}, & 0<\beta&<\frac{1}{d+1},\\
r(\beta)&=\min\left\{\frac{\beta}{2},\frac{1-(d+1)\beta}{2}\right\}.
\end{aligned}
$$

For every finite real moment order p ≥ 1 and either convention, the theorem gives

$$
\bigl(\mathbb E[E_N^p]\bigr)^{1/p}\le C_{p,T} N^{-r(\beta)} .
$$

The expectation is over the initial positions and Brownian motions, after taking the pathwise maximum. For every error exponent 0 < α < r(β) and every probability exponent γ > 0, it also gives

$$
\mathbb P(E_N\ge N^{-\alpha})\le C_{\alpha,\beta,\gamma,T}N^{-\gamma}.
$$

The moment constant depends only on d, T, χ, the regularity bound, β and p. The tail constant depends only on d, T, χ, the regularity bound, β, α and γ. The same constants work for all N ≥ 2, both history conventions, and all λ ≥ 0 and continuum solutions with the specified regularity bound. In three dimensions the balanced cutoff exponent is β = 1/5, giving trajectory error exponent 1/10 in each fixed moment norm. [Theorem from the drivers](ParabolicKS/PhysicalTheorem.lean) · [Balanced cutoff](ParabolicKS/BalancedCutoff.lean)

## 3. Consequences and the role of self-history

For any fixed number k of distinct labels, the joint path law converges to the k-fold product of the reference path law. Against tests bounded by one with Lipschitz constant at most one, the error is bounded by the first-moment estimate above. The same bound holds for the joint positions at each common time, uniformly on [0,T]. For a general positive cutoff sequence tending to zero, the maximum path error converges to zero in probability whenever the following condition holds. [Path and time marginals](ParabolicKS/TimeChaos.lean) · [General cutoff sequences](ParabolicKS/GeneralCutoff.lean)

$$
N\varepsilon_N^{d+1}\longrightarrow\infty .
$$

The zero-cutoff diagonal has a different behavior at fixed N. For a Brownian path with diffusivity one and an absolutely continuous drift with integrable time derivative, almost surely at almost every positive time t, the absolute self-history force has infinite integral on every lag interval from zero to η, for 0 < η ≤ t. This explains why the positive cutoff matters even when the two conventions have the same mean-field limit. [Appendix theorem](ParabolicKS/DiagonalSingularity.lean)

## 4. Checking the statement and the proof

Start with `PaperStatement` to read the quantifiers, the maximum over labels and times, and the event at the non-strict threshold. The equivalence `theorem11Target_iff_paper` identifies this transcription with the Lean target. In `theorem11_from_drivers` the coupled paths are constructed on the given probability space from the continuum solution and the driving variables. The definitions of the drift, both averages and both path equations are in the model file. [PaperStatement.lean](ParabolicKS/PaperStatement.lean) · [MainTheorem.lean](ParabolicKS/MainTheorem.lean) · [PhysicalTheorem.lean](ParabolicKS/PhysicalTheorem.lean) · [Model.lean](ParabolicKS/Model.lean)

With Lean installed through Elan, run the following in PowerShell from the directory containing `lean-toolchain` and `lakefile.toml`. The project pins Lean and mathlib to v4.36.0.

```powershell
lake exe cache get
lake build
lake env lean -DwarningAsError=true checks/Check.lean
```

The last command prints the hypotheses and conclusions, then checks the transitive axiom dependencies of declarations in the `ParabolicKS` namespace. It fails if it finds an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The verified version contains 660 such declarations. All 96 project modules also passed individual kernel replay. [Executable checks](checks/Check.lean)

## 5. Reference

Chen, Wang and Yang proved a mean-field limit for a fully connected particle approximation of the parabolic–parabolic Keller–Segel system with a logarithmic time cutoff. [*Mean-field limit of a particle approximation for the parabolic-parabolic Keller-Segel model* (2022)](https://arxiv.org/abs/2209.01722)

**Tool use.** OpenAI Codex assisted with writing the Lean formalization and drafting the documentation.