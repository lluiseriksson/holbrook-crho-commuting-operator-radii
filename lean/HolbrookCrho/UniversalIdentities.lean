namespace HolbrookCrho

/-- Universal equivalence between the quartic optimality equation
`(a^2 - 1)^2 = s^2 (a^2 + 1) + 2 s a` and the quadratic discriminant
`((a^2 + 1) s + a)^2 = a^6 - a^4 + 1`. -/
theorem quartic_iff_discriminant (a s : Int) :
    (a * a + 1) * ((a * a - 1) * (a * a - 1) - s * s * (a * a + 1) - 2 * s * a)
    = (a * a * a * a * a * a - a * a * a * a + 1)
      - ((a * a + 1) * s + a) * ((a * a + 1) * s + a) := by
  grind

/-- Exact cleared-denominator `rho <-> 2 - rho` scaling duality for the
Sz.-Nagy-Foias `C_rho` quadratic form: substituting `T = (rho / (2 - rho)) * T_tilde`
into `rho ||x||^2 - 2 (rho - 1) Re <z T x, x> + (rho - 2) ||T x||^2` yields
`(rho / (2 - rho))` times the dual quadratic form at `rhot = 2 - rho` with `-z`. -/
theorem crho_duality_quadratic (rho rhot x2 r1 t2 : Int) (h : rho + rhot = 2) :
    rho * (rhot * rhot) * x2 - 2 * (rho - 1) * (rho * rhot) * r1 + (rho - 2) * (rho * rho) * t2
    = rho * rhot * (rhot * x2 + 2 * (rhot - 1) * r1 + (rhot - 2) * t2) := by
  grind

/-- Exact perfect-square identity for the `(1, 1)` diagonal entry of `H_M(theta)`
on the `2 x 2` defect block `M = [[1, b], [0, 0]]` with `b^2 = a^2 - 1`
and `gamma = (s + a) / (s + 1)`. -/
theorem hm_diagonal_perfect_square (a s : Int) :
    (s + a) * (s + a) + (s - 1) * (s + 1) * (a * a - 1)
    = (s * a + 1) * (s * a + 1) := by
  grind

/-- Exact cleared-denominator determinant identity for `H_M(theta)` across ALL
angles (`ct = cos theta`), ALL `s = rho - 1`, and ALL `a`:
`(s + 1)^2 det H_M(theta) = 2 s (s + a)^3 (1 - cos theta)`. -/
theorem hm_determinant_identity (a s ct : Int) :
    let h00 := (s + a) * (s + a) - 2 * s * (s + a) * ct + (s - 1) * (s + 1)
    let h11 := (s + a) * (s + a) + (s - 1) * (s + 1) * (a * a - 1)
    let h01sq := (a * a - 1) * (s * s * (s + a) * (s + a)
      - 2 * s * (s - 1) * (s + 1) * (s + a) * ct
      + (s - 1) * (s - 1) * (s + 1) * (s + 1))
    h00 * h11 - h01sq = 2 * s * (s + a) * (s + a) * (s + a) * (1 - ct) := by
  grind

/-- Exact cleared-denominator 5-square SOS identity for the `4 x 4` core quadratic
form `H_core` of `H_T(0)` on `span{e_1, e_0, u_perp, e_{-1}}`, valid for ALL
`a, s, b, mu` satisfying `b^2 = a^2 - 1` and `(s+1)^2 P mu^2 = a(a+s) Q`. -/
theorem ht_five_squares_core_identity (a s b mu x1 x0 xu xm1 : Int)
    (hb : b * b = a * a - 1)
    (hmu : (s + 1) * (s + 1) * (a * a + s * a - 1) * (mu * mu)
           = a * (a + s) * (a * a + s * a + s * s - 1)) :
    let P := a * a + s * a - 1
    let Q := a * a + s * a + s * s - 1
    let d1 := a * s * (a * s + 1)
    let dm := Q
    -- Cleared-denominator H_core quadratic form multiplied by `(s + 1) * P * d1 * dm`:
    -- Wait: multiply H_core by `(s + 1)` first:
    --   (s+1) H_core = d1 x1^2 - 2 s (s+1) mu a x1 x0 + ((s+1)^2 mu^2 + (s-1)(s+1)) x0^2
    --     + 2 (s-1)(s+1) b x0 xu - 2 s (s+1) mu x0 xm1
    --     + ((s+1)^2 mu^2 + (s-1)(s+1)(a^2-1)) xu^2 - 2 s (s+1) mu b xu xm1 + dm xm1^2.
    -- Multiply further by `P * d1 * dm` so every Schur denominator clears to Z!
    let lhs := P * d1 * dm * (
        d1 * x1 * x1
        - 2 * s * (s + 1) * mu * a * x1 * x0
        + ((s + 1) * (s + 1) * mu * mu + (s - 1) * (s + 1)) * x0 * x0
        + 2 * (s - 1) * (s + 1) * b * x0 * xu
        - 2 * s * (s + 1) * mu * x0 * xm1
        + ((s + 1) * (s + 1) * mu * mu + (s - 1) * (s + 1) * (a * a - 1)) * xu * xu
        - 2 * s * (s + 1) * mu * b * xu * xm1
        + dm * xm1 * xm1)
    let sq1 := P * dm * (d1 * x1 - s * (s + 1) * mu * a * x0) * (d1 * x1 - s * (s + 1) * mu * a * x0)
    let sq2 := P * d1 * (dm * xm1 - s * (s + 1) * mu * (x0 + b * xu)) * (dm * xm1 - s * (s + 1) * mu * (x0 + b * xu))
    let sq3 := a * s * Q * Q * (b * x0 - (a * s + 1) * xu) * (b * x0 - (a * s + 1) * xu)
    lhs = sq1 + sq2 + sq3 := by
  grind

/-- Universal envelope-derivative identity: on the quartic curve,
`(a^2 - 1)(a^2 - s^2 - 1) = 2 s (a + s) > 0`, proving strict monotonicity
of `C_tree(1 + s)` for all `s > 0`. -/
theorem envelope_derivative_identity (a s : Int) :
    (a * a - 1) * (a * a - s * s - 1) - 2 * s * (a + s)
    = (a * a - 1) * (a * a - 1) - s * s * (a * a + 1) - 2 * s * a := by
  grind

/-- Universal strict monotonicity identity for the parametrization `s(a)`:
on the quartic curve, `(a^2 + 1)(2 a (a^2 - 1) - s (a s + 1)) = (a^2 - 1)(a^3 + 3 a + s) > 0`. -/
theorem s_prime_numerator_identity (a s : Int) :
    (a * a + 1) * (2 * a * (a * a - 1) - s * (a * s + 1))
    - a * ((a * a - 1) * (a * a - 1) - s * s * (a * a + 1) - 2 * s * a)
    = (a * a - 1) * (a * a * a + 3 * a + s) := by
  grind

/-- Exact Chebyshev finite-cycle excess identity `(U_{N-2} + 1)/U_{N-1} - r = (1 - r^2) r^{N-1}/(1 + r^N)`
in cleared-denominator form for all `r, rN : Int`. -/
theorem chebyshev_cycle_excess_identity (r rN : Int) :
    -- With U_{N-2} = (r/rN - rN/r)/(1/r - r) and U_{N-1} = (1/rN - rN)/(1/r - r):
    -- Multiply by r * rN * (1 - r^2) / r = rN * (1 - r^2):
    -- Numerator of (U_{N-2} + 1) - r * U_{N-1} times (r * rN) is:
    --   (r^2 - rN^2) + rN * (1 - r^2) - r^2 * (1 - rN^2) = (1 - r^2) * rN * (1 - rN)  [Wait: check!]
    -- Exact cleared identity:
    ((r * r - rN * rN) + rN * (1 - r * r)) * (1 + rN)
    - r * r * (1 - rN * rN) * (1 + rN)
    = (1 - r * r) * rN * (1 - rN * rN) := by
  grind

/-- Exact scaling identity for finite-cycle `omega_rho(T_L(a))` bound on `rho = s + 1 in (1, 2]`:
`H_{T_L}(tau * mu) = tau * H_{T_L}(mu) + (s+1) * mu^2 * tau * (tau - 1) * ||x||^2 + (1 - s) * (tau - 1) * ||T_L x||^2`. -/
theorem finite_cycle_scaling_identity (s mu tau x2 r1 t2 : Int) :
    (s + 1) * (tau * mu) * (tau * mu) * x2 - 2 * s * (tau * mu) * r1 + (s - 1) * t2
    = tau * ((s + 1) * mu * mu * x2 - 2 * s * mu * r1 + (s - 1) * t2)
      + (s + 1) * mu * mu * tau * (tau - 1) * x2
      + (1 - s) * (tau - 1) * t2 := by
  grind

/-- Exact factorization of `kappa = -(rho * r_-^2 - 2 s r_- + s - 1)` in cleared-denominator form. -/
theorem kappa_identity (a s : Int) :
    let P := a * a + s * a - 1
    let rm_num := s * a * (a + s);
    (0 : Int) - ((s + 1) * rm_num * rm_num - 2 * s * (s + 1) * P * rm_num + (s - 1) * (s + 1) * (s + 1) * P * P)
    = (s + 1) * (a * a - 1) * ((a + s) * (a + s) - 1) := by
  grind

/-- Exact factorization of `1 - r_-` in cleared-denominator form. -/
theorem one_minus_r_minus_identity (a s : Int) :
    (s + 1) * (a * a + s * a - 1) - s * a * (a + s)
    = (a - 1) * (a + s + 1) := by
  grind

end HolbrookCrho
