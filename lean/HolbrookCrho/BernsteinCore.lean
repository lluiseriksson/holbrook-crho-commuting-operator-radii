namespace HolbrookCrho

/-- Exact integer power `y ^ n`. -/
def intPow (y : Int) : Nat → Int
  | 0 => 1
  | n + 1 => y * intPow y n

theorem intPow_nonneg {y : Int} (hy : 0 ≤ y) : ∀ n : Nat, 0 ≤ intPow y n
  | 0 => by simp [intPow]
  | n + 1 => Int.mul_nonneg hy (intPow_nonneg hy n)

theorem intPow_pos {y : Int} (hy : 0 < y) : ∀ n : Nat, 0 < intPow y n
  | 0 => by simp [intPow]
  | n + 1 => Int.mul_pos hy (intPow_pos hy n)

/-- Homogenized polynomial evaluation in ascending order:
for `cs = [c_0, c_1, ..., c_d]`, computes `∑_{k=0}^d c_k x^k y^{d - k}`. -/
def evalHomog : List Int → Int → Int → Int
  | [], _, _ => 0
  | [c], _, _ => c
  | c :: rest, x, y => c * intPow y rest.length + x * evalHomog rest x y

theorem evalHomog_cons_nonempty (c : Int) (r : Int) (rs : List Int) (x y : Int) :
    evalHomog (c :: r :: rs) x y = c * intPow y (r :: rs).length + x * evalHomog (r :: rs) x y :=
  rfl

/-- Append a trailing zero coefficient (raises degree by 1, multiplying `evalHomog` by `y`). -/
def shiftY : List Int → List Int
  | [] => []
  | [c] => [c, 0]
  | c :: r :: rs => c :: shiftY (r :: rs)

theorem shiftY_length : ∀ cs : List Int, cs ≠ [] → (shiftY cs).length = cs.length + 1
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: r :: rs, _ => by
    have ih := shiftY_length (r :: rs) (List.cons_ne_nil r rs)
    simp only [shiftY, List.length_cons] at ih ⊢
    omega

theorem shiftY_nonempty : ∀ cs : List Int, cs ≠ [] → shiftY cs ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _ => List.cons_ne_nil _ _

theorem evalHomog_shiftY : ∀ (cs : List Int) (x y : Int),
    cs ≠ [] → evalHomog (shiftY cs) x y = y * evalHomog cs x y
  | [], _, _, h => absurd rfl h
  | [c], x, y, _ => by
    simp [shiftY, evalHomog, intPow]
    grind
  | c :: r :: rs, x, y, _ => by
    have hne : r :: rs ≠ [] := List.cons_ne_nil r rs
    have hne' : shiftY (r :: rs) ≠ [] := shiftY_nonempty (r :: rs) hne
    have hlen : (shiftY (r :: rs)).length = (r :: rs).length + 1 := shiftY_length (r :: rs) hne
    cases hsh : shiftY (r :: rs) with
    | nil => exact absurd hsh hne'
    | cons s ss =>
      simp only [shiftY, hsh, evalHomog_cons_nonempty]
      have hlen' : (s :: ss).length = (r :: rs).length + 1 := by rw [← hsh]; exact hlen
      have ih : evalHomog (s :: ss) x y = y * evalHomog (r :: rs) x y := by
        rw [← hsh]; exact evalHomog_shiftY (r :: rs) x y hne
      rw [hlen', ih]
      simp only [intPow]
      grind

/-- Prepend a leading zero coefficient (raises degree by 1, multiplying `evalHomog` by `x`). -/
def shiftX (cs : List Int) : List Int := 0 :: cs

theorem evalHomog_shiftX : ∀ (cs : List Int) (x y : Int),
    cs ≠ [] → evalHomog (shiftX cs) x y = x * evalHomog cs x y
  | [], _, _, h => absurd rfl h
  | r :: rs, x, y, _ => by
    simp [shiftX, evalHomog]

/-- Pointwise addition of equal-length coefficient lists. -/
def zipAdd : List Int → List Int → List Int
  | [], [] => []
  | a :: as, b :: bs => (a + b) :: zipAdd as bs
  | as, [] => as
  | [], bs => bs

theorem zipAdd_length : ∀ (as bs : List Int), as.length = bs.length →
    (zipAdd as bs).length = as.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [zipAdd, List.length_cons] at *
    have ih := zipAdd_length as bs (by omega)
    omega
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

theorem evalHomog_zipAdd : ∀ (as bs : List Int) (x y : Int),
    as.length = bs.length →
    evalHomog (zipAdd as bs) x y = evalHomog as x y + evalHomog bs x y
  | [], [], _, _, _ => rfl
  | [a], [b], _, _, _ => rfl
  | a :: a2 :: as, b :: b2 :: bs, x, y, h => by
    have hlen : (a2 :: as).length = (b2 :: bs).length := by
      simp only [List.length_cons] at h ⊢; omega
    have hza : (zipAdd (a2 :: as) (b2 :: bs)).length = (a2 :: as).length :=
      zipAdd_length (a2 :: as) (b2 :: bs) hlen
    have ih := evalHomog_zipAdd (a2 :: as) (b2 :: bs) x y hlen
    simp only [zipAdd, evalHomog_cons_nonempty] at *
    rw [hza, ih, hlen]
    grind
  | [_], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _ :: _, [_], _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h

/-- Scale every coefficient by an integer `k`. -/
def scalePoly (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: scalePoly k cs

theorem scalePoly_length (k : Int) : ∀ cs : List Int, (scalePoly k cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp [scalePoly, scalePoly_length k cs]

theorem evalHomog_scalePoly (k : Int) : ∀ (cs : List Int) (x y : Int),
    evalHomog (scalePoly k cs) x y = k * evalHomog cs x y
  | [], _, _ => by simp [scalePoly, evalHomog]
  | [c], _, _ => by simp [scalePoly, evalHomog]
  | c :: r :: rs, x, y => by
    have ih := evalHomog_scalePoly k (r :: rs) x y
    have hlen := scalePoly_length k (r :: rs)
    simp only [scalePoly] at ih hlen ⊢
    simp only [evalHomog_cons_nonempty, hlen, ih]
    grind

/-- Coefficient list of `(q + p)^d` in ascending powers of `p`. -/
def pow11 : Nat → List Int
  | 0 => [1]
  | d + 1 => zipAdd (shiftY (pow11 d)) (shiftX (pow11 d))

theorem pow11_length : ∀ d : Nat, (pow11 d).length = d + 1
  | 0 => rfl
  | d + 1 => by
    simp only [pow11]
    have hlen : (pow11 d).length = d + 1 := pow11_length d
    have hne : pow11 d ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hsy : (shiftY (pow11 d)).length = d + 2 := by rw [shiftY_length _ hne, hlen]
    have hsx : (shiftX (pow11 d)).length = d + 2 := by simp [shiftX, hlen]
    rw [zipAdd_length _ _ (by omega), hsy]

theorem evalHomog_pow11 : ∀ (d : Nat) (p q : Int),
    evalHomog (pow11 d) p q = intPow (q + p) d
  | 0, _, _ => rfl
  | d + 1, p, q => by
    simp only [pow11]
    have hlen : (pow11 d).length = d + 1 := pow11_length d
    have hne : pow11 d ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hsy : (shiftY (pow11 d)).length = d + 2 := by rw [shiftY_length _ hne, hlen]
    have hsx : (shiftX (pow11 d)).length = d + 2 := by simp [shiftX, hlen]
    rw [evalHomog_zipAdd _ _ p q (by omega)]
    rw [evalHomog_shiftY _ p q hne, evalHomog_shiftX _ p q hne, evalHomog_pow11 d p q]
    simp only [intPow]
    grind

/-- Multiply a homogenized polynomial in `(p, q)` by `(2*q + p)`. -/
def mul21 (cs : List Int) : List Int :=
  zipAdd (scalePoly 2 (shiftY cs)) (shiftX cs)

theorem mul21_length (cs : List Int) (hne : cs ≠ []) :
    (mul21 cs).length = cs.length + 1 := by
  simp only [mul21]
  have hsy := shiftY_length cs hne
  have hsc : (scalePoly 2 (shiftY cs)).length = cs.length + 1 := by rw [scalePoly_length, hsy]
  have hsx : (shiftX cs).length = cs.length + 1 := by simp [shiftX]
  rw [zipAdd_length _ _ (by omega), hsc]

theorem evalHomog_mul21 (cs : List Int) (p q : Int) (hne : cs ≠ []) :
    evalHomog (mul21 cs) p q = (2 * q + p) * evalHomog cs p q := by
  simp only [mul21]
  have hsy := shiftY_length cs hne
  have hsc : (scalePoly 2 (shiftY cs)).length = cs.length + 1 := by rw [scalePoly_length, hsy]
  have hsx : (shiftX cs).length = cs.length + 1 := by simp [shiftX]
  rw [evalHomog_zipAdd _ _ p q (by omega)]
  rw [evalHomog_scalePoly, evalHomog_shiftY _ p q hne, evalHomog_shiftX _ p q hne]
  grind

/-- Exact Mobius-Bernstein transform on `[1, 2]`: maps `P(a)` to the exact
integer coefficients of `(q + p)^d P((2q + p)/(q + p))` in ascending powers of `p`. -/
def bernstein12 : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: r :: rs =>
    zipAdd (scalePoly c (pow11 (r :: rs).length)) (mul21 (bernstein12 (r :: rs)))

theorem bernstein12_length : ∀ cs : List Int, (bernstein12 cs).length = cs.length
  | [] => rfl
  | [_] => rfl
  | c :: r :: rs => by
    simp only [bernstein12]
    have ih := bernstein12_length (r :: rs)
    have hne : bernstein12 (r :: rs) ≠ [] := by
      intro h; rw [h] at ih; simp at ih
    have h1 : (scalePoly c (pow11 (r :: rs).length)).length = (r :: rs).length + 1 := by
      rw [scalePoly_length, pow11_length]
    have h2 : (mul21 (bernstein12 (r :: rs))).length = (r :: rs).length + 1 := by
      rw [mul21_length _ hne, ih]
    rw [zipAdd_length _ _ (by omega), h1]
    simp

theorem evalHomog_bernstein12 : ∀ (cs : List Int) (p q : Int),
    evalHomog (bernstein12 cs) p q = evalHomog cs (2 * q + p) (q + p)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: r :: rs, p, q => by
    simp only [bernstein12, evalHomog_cons_nonempty]
    have ih_len := bernstein12_length (r :: rs)
    have hne : bernstein12 (r :: rs) ≠ [] := by
      intro h; rw [h] at ih_len; simp at ih_len
    have h1 : (scalePoly c (pow11 (r :: rs).length)).length = (r :: rs).length + 1 := by
      rw [scalePoly_length, pow11_length]
    have h2 : (mul21 (bernstein12 (r :: rs))).length = (r :: rs).length + 1 := by
      rw [mul21_length _ hne, ih_len]
    rw [evalHomog_zipAdd _ _ p q (by omega)]
    rw [evalHomog_scalePoly, evalHomog_pow11, evalHomog_mul21 _ p q hne]
    rw [evalHomog_bernstein12 (r :: rs) p q]

/-- Boolean check that all entries in a list of integers are nonnegative. -/
def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonneg cs

theorem evalHomog_nonneg_of_allNonneg : ∀ (cs : List Int) (p q : Int),
    0 ≤ p → 0 ≤ q → allNonneg cs = true → 0 ≤ evalHomog cs p q
  | [], _, _, _, _, _ => by simp [evalHomog]
  | [c], _, _, _, _, h => by
    simp [allNonneg, evalHomog] at h ⊢
    exact h
  | c :: r :: rs, p, q, hp, hq, h => by
    have h1 : 0 ≤ c ∧ allNonneg (r :: rs) = true := by
      unfold allNonneg at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    have ih := evalHomog_nonneg_of_allNonneg (r :: rs) p q hp hq h1.2
    simp only [evalHomog_cons_nonempty]
    exact Int.add_nonneg
      (Int.mul_nonneg h1.1 (intPow_nonneg hq _))
      (Int.mul_nonneg hp ih)

/-- Boolean certificate check: `bernstein12 cs` has strictly positive constant term
(`b_0 > 0`) and all remaining coefficients nonnegative (`b_k >= 0`). -/
def checkBernsteinPos12 (cs : List Int) : Bool :=
  match bernstein12 cs with
  | [] => false
  | b0 :: rest => decide (0 < b0) && allNonneg rest

/-- MASTER UNIVERSAL BERNSTEIN POSITIVITY THEOREM:
If `checkBernsteinPos12 cs = true`, then for EVERY `p ≥ 0` and `q > 0`
(parametrizing EVERY rational `a = (2q + p)/(q + p) ∈ (1, 2]`),
the homogenized polynomial `evalHomog cs (2q + p) (q + p)` is STRICTLY POSITIVE. -/
theorem pos_on_1_2_of_bernstein (cs : List Int) (hcert : checkBernsteinPos12 cs = true)
    (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog cs (2 * q + p) (q + p) := by
  rw [← evalHomog_bernstein12 cs p q]
  unfold checkBernsteinPos12 at hcert
  cases hb : bernstein12 cs with
  | nil => rw [hb] at hcert; simp at hcert
  | cons b0 rest =>
    rw [hb] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    cases rest with
    | nil =>
      simp only [evalHomog]
      exact hcert.1
    | cons b1 bs =>
      simp only [evalHomog_cons_nonempty]
      have hterm1 : 0 < b0 * intPow q (b1 :: bs).length :=
        Int.mul_pos hcert.1 (intPow_pos hq _)
      have hterm2 : 0 ≤ p * evalHomog (b1 :: bs) p q :=
        Int.mul_nonneg hp (evalHomog_nonneg_of_allNonneg (b1 :: bs) p q hp (Int.le_of_lt hq) hcert.2)
      omega

end HolbrookCrho
