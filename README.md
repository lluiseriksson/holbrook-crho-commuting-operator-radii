# The Exact Commuting Operator-Radius Constant $C_{\mathrm{mix}}(\rho)$ for All $0 < \rho \le 2$

Companion verification repository for the manuscript:

> **Lluis Eriksson**, *The Exact Commuting Operator-Radius Constant $C_{\mathrm{mix}}(\rho)$ for All $0 < \rho \le 2$* (December 2026).

## Main Result

For every complex Hilbert space $\mathcal{H}$, every $\rho \in (0, 2]$, and all bounded linear operators $S, T \in \mathcal{B}(\mathcal{H})$ with $ST = TS$,

$$\omega_\rho(ST) \le C_{\mathrm{mix}}(\rho)\,\|S\|\,\omega_\rho(T),$$

where $s := |\rho - 1| \in [0, 1]$, $a = a(s) \in [1, 2]$ is the unique root in $[1, \infty)$ of $(a^2 - 1)^2 = s^2(a^2 + 1) + 2sa$, and

$$C_{\mathrm{mix}}(\rho) = C_{\mathrm{mix}}(2 - \rho) = \sqrt{\frac{(a + s)(a^2 + sa - 1)}{a\,(a^2 + sa + s^2 - 1)}}.$$

This generalizes the endpoint determination $C_{\mathrm{mix}}(2) = \sqrt{5}/2$ (`ARR-2026-6F63CWDNF79C28Y5`) to a complete closed-form curve across all $0 < \rho \le 2$, with exact attainment on $\ell^2(\mathbb{Z}) \oplus \mathbb{C}$, a non-analytic $s^{3/2}$ cusp at $\rho = 1$, strict contraction $\rho \le C_{\mathrm{pure}}(\rho) \le \rho\,C_{\mathrm{mix}}(2 - \rho) < 1$ on $(0, 1)$, explicit finite-dimensional cycles converging exponentially on $(0, 2]$, and the unconditional lower bound $C_{\mathrm{mix}}(\rho) \ge C_{\mathrm{tree}}(\rho) \nearrow 2/\sqrt{3} > 1$ for $\rho > 2$ (proving asymptotic non-commutation of $\lim_{\rho\to\infty}$ and $\sup_{ST=TS}$).

## Three-Layer Verification Stack

1. **Layer 1: Zero-float exact symbolic verifier (`python/verify_zero_float.py`)**
   - Pure Python stdlib arithmetic over $\mathbb{Q}(a)[\sqrt{a^6 - a^4 + 1}]$ with self-audited `AST = (0, 0, 0)` (zero float literals, zero `float()` calls, zero float imports).
   - Verifies all algebraic identities, all four dual determinant vanishings, exact specialization at $a = 2$ ($\rho = 2$), single-interval $[1, 2]$ pure-integer Bernstein positivity of all 12 witnesses (36 integer polynomials, 0 negative coefficients), the five-square $H_T(0)$ Schur complement, the $H_M$ identities, and 80-bit exact rational brackets.
   - Deterministically generates `artifacts/certificates.json`.
   ```bash
   python python/verify_zero_float.py
   ```
2. **Layer 2: Independent complex-matrix test suite (`tests/test_crho_commuting.py`)**
   - 33 `pytest -W error` tests checking PSDness of all 7 dual matrices, the exact Hilbert-space SOS identity on random commuting complex pairs, finite-cycle convergence on $(0, 2]$, $\rho > 2$ lower bounds up to $\rho = 25$, circular unitary symmetry, strict contraction on $(0, 1)$, and two negative controls.
   ```bash
   pytest -W error -v
   ```
3. **Layer 3: Pure-Init Lean 4.36.0 formalization (`lean/HolbrookCrho/`)**
   - Zero external dependencies (no Mathlib), zero `sorry`, zero warnings under `-DwarningAsError=true`, standard Lean core axioms only (`propext`, `Classical.choice`, `Quot.sound`; no `native_decide`), 59 exported theorems across `UniversalIdentities.lean` (11), `BernsteinCore.lean` (2), and `BernsteinCerts.lean` (46).
   ```bash
   cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
   ```
4. **Layer 4: Manuscript (`paper/main.tex`)**
   - Compiles cleanly with two passes of `pdflatex` with zero warnings and zero overfull/underfull hboxes.

## License

MIT License. Copyright (c) 2026 Lluis Eriksson.
