import HolbrookCrho.BernsteinCore

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace HolbrookCrho

/-- Exact integer polynomial multiplication (ascending order). -/
def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs =>
    let t1 := bs.map (fun b => a * b)
    let t2 := 0 :: polyMul as bs
    let rec addL : List Int → List Int → List Int
      | [], ys => ys
      | xs, [] => xs
      | x :: xs, y :: ys => (x + y) :: addL xs ys
    addL t1 t2

/-- Exact integer polynomial subtraction (ascending order). -/
def polySub : List Int → List Int → List Int
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

/-- Trim trailing zeros from an integer polynomial. -/
def polyTrim (cs : List Int) : List Int :=
  (cs.reverse.dropWhile (fun c => c == 0)).reverse

/-- Discriminant polynomial `D^2(a) = 1 - a^4 + a^6`. -/
def polyD2 : List Int := [1, 0, 0, 0, -1, 0, 1]

/-- Exact polynomials for `t = g / mu` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def t_ratio_den : List Int := [1, 0, -3, 0, -1, 0, 3]
def t_ratio_U : List Int := [1, 0, -5, 0, -1, 0, 3, 0, -6]
def t_ratio_V : List Int := [0, 0, 0, 2, 0, 6]
theorem cert_t_ratio_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog t_ratio_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein t_ratio_den (by decide) p q hp hq
def t_ratio_N : List Int := [-1, 0, 10, 0, -23, 0, -12, 0, 65, 0, -22, 0, -41, 0, 24]
theorem cert_t_ratio_N_eq : polyTrim (polySub (polyMul (polyMul t_ratio_V t_ratio_V) polyD2) (polyMul t_ratio_U t_ratio_U)) = t_ratio_N := by decide
theorem cert_t_ratio_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog t_ratio_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein t_ratio_V (by decide) p q hp hq
theorem cert_t_ratio_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog t_ratio_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein t_ratio_N (by decide) p q hp hq

/-- Exact polynomials for `1 - g / mu` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def one_minus_t_den : List Int := [1, 0, -3, 0, -1, 0, 3]
def one_minus_t_U : List Int := [0, 0, 1, 0, 0, 0, 0, 0, 3]
def one_minus_t_V : List Int := [0, 0, 0, -1, 0, -3]
theorem cert_one_minus_t_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_t_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_t_den (by decide) p q hp hq
def one_minus_t_N : List Int := [0, 0, 0, 0, 1, 0, -1, 0, -6, 0, -2, 0, 5, 0, 3]
theorem cert_one_minus_t_N_eq : polyTrim (polySub (polyMul one_minus_t_U one_minus_t_U) (polyMul (polyMul one_minus_t_V one_minus_t_V) polyD2)) = one_minus_t_N := by decide
theorem cert_one_minus_t_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_t_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_t_U (by decide) p q hp hq
theorem cert_one_minus_t_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_t_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_t_N (by decide) p q hp hq

/-- Exact polynomials for `1 - g^2` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def one_minus_g2_den : List Int := [-4, 12, -9, -4, 30, -72, 85, -72, 48, -4, -15, 12, -10, 0, 3]
def one_minus_g2_U : List Int := [-1, 3, -7, 9, 4, -28, 78, -74, 55, 11, -63, 53, 26, -42, 52, -20, -28, 24, 12]
def one_minus_g2_V : List Int := [-1, 3, 3, -11, 6, -4, -26, 26, -13, -45, 47, -43, 8, 22, -24, -12]
theorem cert_one_minus_g2_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_g2_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_g2_den (by decide) p q hp hq
def one_minus_g2_N : List Int := [0, 0, 20, -100, 165, -30, -482, 1490, -2356, 1770, 1062, -5854, 10669, -12040, 8260, -1460, -5244, 7524, -3488, -2320, 6799, -7710, 3878, 58, -2116, 2642, -1146, -78, 287, -348, 88, 72, -12]
theorem cert_one_minus_g2_N_eq : polyTrim (polySub (polyMul one_minus_g2_U one_minus_g2_U) (polyMul (polyMul one_minus_g2_V one_minus_g2_V) polyD2)) = one_minus_g2_N := by decide
theorem cert_one_minus_g2_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_g2_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_g2_U (by decide) p q hp hq
theorem cert_one_minus_g2_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog one_minus_g2_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein one_minus_g2_N (by decide) p q hp hq

/-- Exact polynomials for `c_c / L_0` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def cc_h_den : List Int := [8, -28, 42, -45, -13, 164, -332, 508, -580, 468, -304, 82, 82, -100, 92, -36, -12, 8, -10, 3, 3]
def cc_h_U : List Int := [0, 0, 0, 0, 4, -2, 7, 21, -27, 56, 1, -46, 139, -72, -9, 150, -157, 60, 131, -94, 73, 26, -82, 17, 48, 12]
def cc_h_V : List Int := [0, 0, 0, 0, -4, 2, -7, -20, 23, -54, -9, 42, -121, 70, -13, -128, 77, -50, -39, 58, -23, -48, -12]
theorem cert_cc_h_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog cc_h_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein cc_h_den (by decide) p q hp hq
def cc_h_N : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -20, 30, -43, -38, 165, -330, 561, -414, 121, 422, -1263, 1330, -1231, 510, 813, -1206, 1629, -1222, 175, 174, -769, 706, -285, 198, 123, -126, 43, -58, -21, 10, -1, 6, 3]
theorem cert_cc_h_N_eq : polyTrim (polySub (polyMul cc_h_U cc_h_U) (polyMul (polyMul cc_h_V cc_h_V) polyD2)) = cc_h_N := by decide
theorem cert_cc_h_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog cc_h_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein cc_h_U (by decide) p q hp hq
theorem cert_cc_h_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog cc_h_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein cc_h_N (by decide) p q hp hq

/-- Exact polynomials for `denom_b / L_0` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def denom_b_den : List Int := [-2, 1, -1, 1, 1]
def denom_b_U : List Int := [-1, 1, -1, 0, 2, 1]
def denom_b_V : List Int := [1, -2, -1]
theorem cert_denom_b_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog denom_b_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein denom_b_den (by decide) p q hp hq
def denom_b_N : List Int := [0, 2, 1, -6, -3, -2, -1, 6, 3]
theorem cert_denom_b_N_eq : polyTrim (polySub (polyMul denom_b_U denom_b_U) (polyMul (polyMul denom_b_V denom_b_V) polyD2)) = denom_b_N := by decide
theorem cert_denom_b_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog denom_b_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein denom_b_U (by decide) p q hp hq
theorem cert_denom_b_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog denom_b_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein denom_b_N (by decide) p q hp hq

/-- Exact polynomials for `(S_-)_{0,0} / L_0` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def sm_00_den : List Int := [8, -28, 42, -45, -13, 164, -332, 508, -580, 468, -304, 82, 82, -100, 92, -36, -12, 8, -10, 3, 3]
def sm_00_U : List Int := [0, 0, 0, -4, -2, -1, -25, 7, -4, -69, 67, -36, -102, 127, -113, -88, 192, -119, -67, 100, -132, -22, 106, -11, -48, -12]
def sm_00_V : List Int := [0, 0, 0, 4, 2, 1, 26, -8, 7, 63, -44, 34, 93, -113, 70, 84, -87, 97, 32, -82, 17, 48, 12]
theorem cert_sm_00_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm_00_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm_00_den (by decide) p q hp hq
def sm_00_N : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -20, 6, 17, -96, 214, -128, -26, 336, -810, 584, -134, -512, 1550, -1216, 462, 320, -1690, 1380, -580, 32, 1090, -896, 338, -144, -414, 328, -74, 64, 90, -64, -6, -8, -10, 6, 3]
theorem cert_sm_00_N_eq : polyTrim (polySub (polyMul (polyMul sm_00_V sm_00_V) polyD2) (polyMul sm_00_U sm_00_U)) = sm_00_N := by decide
theorem cert_sm_00_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm_00_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm_00_V (by decide) p q hp hq
theorem cert_sm_00_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm_00_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm_00_N (by decide) p q hp hq

/-- Exact polynomials for `(S_{-1})_{0,0} / L_0` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def sm1_00_den : List Int := [2, -3, -2, 4, -12, 17, -4, 0, 10, -17, 6, -4, 0, 3]
def sm1_00_U : List Int := [1, 1, -4, -4, -2, -7, 10, -4, 0, -3, -10, -4, 6, -1, -6, -4, 11, -6, -6]
def sm1_00_V : List Int := [-1, 0, 2, 2, 9, -4, 2, 6, 1, -4, 6, 2, 7, -8, 6, 6]
theorem cert_sm1_00_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm1_00_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm1_00_den (by decide) p q hp hq
def sm1_00_N : List Int := [0, -2, 3, 12, -19, 2, 3, -72, 109, -26, 3, 212, -331, -22, 139, -176, 253, -6, -79, 52, -81, 166, -223, -136, 287, -94, 73, 108, -209, -18, 81, 0, -9]
theorem cert_sm1_00_N_eq : polyTrim (polySub (polyMul (polyMul sm1_00_V sm1_00_V) polyD2) (polyMul sm1_00_U sm1_00_U)) = sm1_00_N := by decide
theorem cert_sm1_00_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm1_00_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm1_00_V (by decide) p q hp hq
theorem cert_sm1_00_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sm1_00_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sm1_00_N (by decide) p q hp hq

/-- Exact polynomials for `(D Y_{s0} D)_{0,0}` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def ys0_00_den : List Int := [0, 0, -1, 0, 8, 0, -18, 0, 0, 0, 27]
def ys0_00_U : List Int := [-1, 6, -7, -1, 12, -23, 1, 33, -9, -19, 4, 4]
def ys0_00_V : List Int := [-1, 5, -11, -2, 25, -7, -17, 4, 4]
theorem cert_ys0_00_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog ys0_00_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein ys0_00_den (by decide) p q hp hq
theorem cert_ys0_00_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog ys0_00_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein ys0_00_U (by decide) p q hp hq
theorem cert_ys0_00_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog ys0_00_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein ys0_00_V (by decide) p q hp hq

/-- Exact polynomials for `minor_{22}(D Y_{s0} D) / (1 - s)` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def minor22_ys0_den : List Int := [0, -1, 0, 18, 0, -107, 0, 172, 0, 441, 0, -1198, 0, -909, 0, 2160, 0, 1728]
def minor22_ys0_U : List Int := [-1, 9, -38, 42, -13, -48, 174, -116, -43, 105, -250, 98, 185, -90, 66, -32, -112, 32, 32]
def minor22_ys0_V : List Int := [-1, 10, -30, 62, -10, -100, 84, -100, 35, 170, -94, 22, -16, -96, 32, 32]
theorem cert_minor22_ys0_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_ys0_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_ys0_den (by decide) p q hp hq
theorem cert_minor22_ys0_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_ys0_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_ys0_U (by decide) p q hp hq
theorem cert_minor22_ys0_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_ys0_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_ys0_V (by decide) p q hp hq

/-- Exact polynomials for `(D S_+ D)_{0,0}` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def sp_00_den : List Int := [0, 1, 0, -8, 0, 12, 0, 40, 0, -74, 0, -120, 0, 108, 0, 216, 0, 81]
def sp_00_U : List Int := [1, -6, 17, -9, -2, -8, -9, 19, 2, 10, -17, -27, 30, 20, -23, 1, 1]
def sp_00_V : List Int := [1, -7, 12, -14, 7, -1, -8, 28, 7, -25, -20, 18, 1, 1]
theorem cert_sp_00_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sp_00_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sp_00_den (by decide) p q hp hq
def sp_00_N : List Int := [0, -2, 3, 26, -40, -124, 199, 220, -392, 138, -97, -978, 1536, 728, -1581, 1192, -1424, -1742, 3209, -298, -424, 1380, -2219, -324, 1176, -378, 405, 162, -432, 0, 81]
theorem cert_sp_00_N_eq : polyTrim (polySub (polyMul (polyMul sp_00_V sp_00_V) polyD2) (polyMul sp_00_U sp_00_U)) = sp_00_N := by decide
theorem cert_sp_00_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sp_00_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sp_00_V (by decide) p q hp hq
theorem cert_sp_00_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog sp_00_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein sp_00_N (by decide) p q hp hq

/-- Exact polynomials for `minor_{22}(D S_+ D) / (1 - s)` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def minor22_sp_den : List Int := [-1, 0, 20, 0, -134, 0, 220, 0, 1101, 0, -3528, 0, -4580, 0, 18808, 0, 18665, 0, -48892, 0, -67062, 0, 35820, 0, 110187, 0, 71280, 0, 15552]
def minor22_sp_U : List Int := [0, -1, 11, -59, 117, -241, 246, -233, 48, 430, -266, 458, -522, -218, -164, 126, 772, -397, -161, -7, -563, 683, 454, -549, 20, 0, 8, 8]
def minor22_sp_V : List Int := [0, -1, 12, -49, 154, -184, 276, -276, 48, 110, -424, 530, -628, 104, 360, 164, 248, 75, -484, -505, 426, 24, 4, 8, 8]
theorem cert_minor22_sp_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_sp_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_sp_den (by decide) p q hp hq
def minor22_sp_N : List Int := [0, 0, 0, -2, 3, 48, -73, -436, 678, 1664, -2714, -450, 1507, -15584, 23151, 32464, -56488, 49536, -58072, -199492, 324006, -51040, -23186, 626952, -965948, -83072, 438084, -1222868, 1792766, 318336, -1088938, 1568720, -2193912, -428416, 1426984, -1330554, 1781623, 305584, -1123653, 720012, -927226, -115200, 532806, -225450, 280575, 18144, -139941, 31104, -37584, 0, 15552]
theorem cert_minor22_sp_N_eq : polyTrim (polySub (polyMul (polyMul minor22_sp_V minor22_sp_V) polyD2) (polyMul minor22_sp_U minor22_sp_U)) = minor22_sp_N := by decide
theorem cert_minor22_sp_V_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_sp_V (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_sp_V (by decide) p q hp hq
theorem cert_minor22_sp_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog minor22_sp_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein minor22_sp_N (by decide) p q hp hq

/-- Exact polynomials for `1 - (1 - s)^2 C_mix(1 + s)^2` in `Q(a)[sqrt(a^6 - a^4 + 1)]`. -/
def kpk_gap_den : List Int := [0, 0, -1, 0, 1, 0, 5, 0, 3]
def kpk_gap_U : List Int := [1, 3, 4, 4, 0, -3, -2, -2, 4, 2, -1]
def kpk_gap_V : List Int := [-1, -3, -4, -4, -1, 2, 2, -1]
theorem cert_kpk_gap_den_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog kpk_gap_den (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein kpk_gap_den (by decide) p q hp hq
def kpk_gap_N : List Int := [0, 0, 0, 0, -1, -2, 2, 4, 6, 10, -7, -8, -9, -14, 8, 4, 4, 6, -3]
theorem cert_kpk_gap_N_eq : polyTrim (polySub (polyMul kpk_gap_U kpk_gap_U) (polyMul (polyMul kpk_gap_V kpk_gap_V) polyD2)) = kpk_gap_N := by decide
theorem cert_kpk_gap_U_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog kpk_gap_U (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein kpk_gap_U (by decide) p q hp hq
theorem cert_kpk_gap_N_pos (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < evalHomog kpk_gap_N (2 * q + p) (q + p) :=
  pos_on_1_2_of_bernstein kpk_gap_N (by decide) p q hp hq

end HolbrookCrho
