# Exact Quantum Boolean and Bohr Radii of Qudit Matrix Algebras

Companion verification repository for:

> **Lluis Eriksson**, *Exact Quantum Boolean and Bohr Radii of Qudit Matrix Algebras: The Purity--Weight-Enumerator Law, Entanglement Phase Transitions, Non-Hermitian Collapse, and Strict Quantum--Classical Separation* (2026).

## Main Results

1. **Exact Pure-State Duality & Universal Purity--Weight-Enumerator Law (Theorem 1):**
   For every $K \ge 2$, $n \ge 1$, every Hermitian trace-orthonormal basis $\mathcal{B} = \{I_K, E_1, \dots, E_{K^2-1}\}$ of $M_K(\mathbb{C})$, every pure state $|\psi\rangle \in (\mathbb{C}^K)^{\otimes n}$, and every $y \in [0, 1]$:
   $$A_\psi(1, y) := \sum_\alpha y^{|\alpha|}|\langle\psi|E_\alpha|\psi\rangle|^2 = \sum_{S \subseteq [n]} y^{|S|}(1-y)^{n-|S|} K^{|S|}\operatorname{Tr}(\rho_S^2) \le \bigl(1 + (K-1)y\bigr)^n,$$
   with equality for $y \in (0, 1)$ if and only if $|\psi\rangle$ is a product state. Equalized weighted Cauchy--Schwarz at $c = \sqrt{K+1}$ gives the universal subcritical product-state ceiling $\sum_\alpha r^{|\alpha|}|\langle\psi|E_\alpha|\psi\rangle| \le (1 + (K-1)\sqrt{K+1}\,r)^n$ for all $r \in [0, (K+1)^{-1/2}]$.

2. **Exact Closed-Form Quantum Boolean Radius (Theorem 2 — Resolves Volberg--Zhang *Math. Ann.* 2024 Remark 5.6):**
   $$\mathrm{qBr}_{n,2,\mathrm{Pauli}}(\mathrm{all}) = \frac{2^{1/n} - 1}{\sqrt{3}} \quad (\forall\, n \ge 1), \qquad \inf_{\mathcal{B}} \mathrm{qBr}_{n,K,\mathcal{B}}(\mathrm{all}) = \frac{2^{1/n} - 1}{(K-1)\sqrt{K+1}} \quad (\forall\, K \ge 2, n \ge 1).$$

3. **Entanglement Phase Transition of the Weighted Pauli/Qudit $\ell_1$-Norm (Theorem 3):**
   Exact product-state rigidity for $r \le r_{\mathrm{rig}}(K) = (K+1)^{-1/2}$ vs. exponential Haar-state entanglement advantage for all $r > r_{\mathrm{Haar}}(K) = \frac{\sqrt{K+1}+\sqrt{K}}{(\sqrt{K}+1)\sqrt{K+1}}$ (in particular at $r = 1$, stabilizer Rényi-$\frac{1}{2}$ magic, for all $K \ge 2$), proved non-asymptotically via exact $S_4$ Weingarten fourth moments, plus an explicit $2$-qubit rotated-Bell crossover at $r > \sqrt{3}$.

4. **Non-Hermitian Collapse vs. $\ell_2$-Bohr & Centered Complex Radii (Theorem 4 — Resolves Volberg--Zhang Remark 5.4):**
   $\mathrm{qBr}_{n,K,\mathcal{B}}^{\mathbb{C}}(\mathrm{all}) = 0$, while $\mathrm{qBr}_{n,K,\mathcal{B}}^{(2)}(\mathrm{all}) \ge \sqrt{\frac{2^{1/n}-1}{K^2-1}}$ and $\mathrm{qBr}_{n,K,\mathcal{B}}^{\mathbb{C},0}(\mathrm{all}) \ge \sqrt{\frac{2^{1/n}-1}{K^2-1}}$, both attaining exact equality $\frac{1}{\sqrt{3}}$ at $n=1, K=2$.

5. **Strict Quantum--Classical Separation on Homogeneous Observables (Theorem 5 — Tightens Volberg--Zhang Theorem 5.5 from Both Sides):**
   $$\frac{1}{B(K,\mathcal{B})\sqrt{K^2-1}} \le \liminf_{n\to\infty}\sqrt{\frac{n}{\ln n}}\,\mathrm{qBr}_{n,K,\mathcal{B}}(\mathrm{hom}) \le \limsup_{n\to\infty}\sqrt{\frac{n}{\ln n}}\,\mathrm{qBr}_{n,K,\mathcal{B}}(\mathrm{hom}) \le \frac{1}{\sqrt{K^2-1}} < 1,$$
   narrowing the qubit interval from $\bigl[\frac{1}{3\sqrt{3}}, 1\bigr]$ to $\bigl[\frac{1}{3}, \frac{1}{\sqrt{3}}\bigr]$.

## Repository Structure

- `lean/QuantumBohr.lean` — Standalone, Mathlib-free Lean 4.36.0 (`Init` only) formalization of 18 universal theorems (`0 sorryAx`, `0 native_decide`, `0 Classical.choice`).
- `lean/AuditAxioms.lean` — Exhaustive `#print axioms` audit for all 18 Lean theorems (3 axiom-free, 15 `[propext, Quot.sound]`).
- `scripts/verify_zero_float.py` — AST-audited zero-float SymPy symbolic verification suite (`0` float literals, `0` `ast.Div`).
- `tests/test_quantum_bohr.py` — Pytest test harness (6/6 tests passing).
- `paper/paper.tex` — LaTeX source of the manuscript (CC-BY-4.0).

## Quick Verification

```bash
# Lean 4.36.0 formalization & axiom audit
cd lean && lake build

# Zero-float SymPy test suite
pytest -v tests/test_quantum_bohr.py
```

## Licenses

- Code, Lean 4 formalization, and verification scripts: **MIT License** (`LICENSE`).
- Manuscript (`paper/paper.tex`): **CC-BY-4.0**.
