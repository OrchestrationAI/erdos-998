module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp

public section

open Finset
noncomputable section
namespace Book998
/- A return close to zero from the right repeats any prescribed finite prefix.
   Start with a prefix that contains both a near maximum and a near minimum. -/
def hits (a u v : ℝ) (n : ℕ) : ℕ :=
  ((range n).filter (fun i : ℕ => u ≤ Int.fract (((i:ℝ)+1)*a) ∧
    Int.fract (((i:ℝ)+1)*a) < v)).card

def D (a u v : ℝ) (n : ℕ) : ℝ := hits a u v n - (n:ℝ)*(v-u)
def Bounded (a u v : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, |D a u v n| ≤ C

lemma repeatPrefix (a u v : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ p : ℤ, 0 ≤ k*a-p → k*a-p < δ →
      D a u v (k+n) = D a u v k + D a u v n := by
  induction n with
  | zero => exact ⟨1, by norm_num, fun k _ _ _ => by simp [D,hits]⟩
  | succ n ih =>
    obtain ⟨δ,hd,step⟩ := ih
    let y := ((n:ℝ)+1)*a
    let x := Int.fract y
    have x1 : x < 1 := Int.fract_lt_one _
    have stable (c : ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t < r →
        (c ≤ x+t ↔ c ≤ x) := by
      by_cases hc : c ≤ x
      · exact ⟨1,by norm_num,fun t ht _ => iff_of_true (by linarith) hc⟩
      · exact ⟨c-x,by linarith,fun t _ hh => iff_of_false (by linarith) hc⟩
    obtain ⟨r,hr,R⟩ := stable u
    obtain ⟨s,hs,S⟩ := stable v
    refine ⟨min δ (min (1-x) (min r s)), by positivity, ?_⟩
    intro k p h0 h
    simp only [lt_min_iff] at h
    have E : Int.fract ((((k+n:ℕ):ℝ)+1)*a) = x+(k*a-p) := by
      rw [show (((k+n:ℕ):ℝ)+1)*a = (x+(k*a-p)) + ((⌊y⌋+p : ℤ) : ℝ) by
        unfold x; rw [Int.fract]; push_cast; unfold y; ring, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg y) h0, by linarith [h.2.1]⟩
    have same : (u ≤ Int.fract ((((k+n:ℕ):ℝ)+1)*a) ∧
        Int.fract ((((k+n:ℕ):ℝ)+1)*a) < v) ↔ (u ≤ x ∧ x < v) := by
      rw [E,R _ h0 h.2.2.1,← not_le, S _ h0 h.2.2.2,not_le]
    have hit (m : ℕ) : hits a u v (m+1) = hits a u v m +
        (if u ≤ Int.fract (((m:ℝ)+1)*a) ∧ Int.fract (((m:ℝ)+1)*a) < v then 1 else 0) := by
      simp only [hits,card_filter,sum_range_succ]
    have old := step k p h0 h.1
    unfold D at *
    rw [← Nat.add_assoc,hit,hit n,if_congr same rfl rfl]
    unfold x y
    push_cast at *
    linarith

lemma returns {a u v : ℝ} (hb : Bounded a u v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ p : ℤ, 0 ≤ k*a-p → k*a-p < δ →
      ∃ b : ℤ, |k*(v-u)-b| < 1/32 := by
  obtain ⟨C,N,h⟩ := hb
  let T := Set.range (fun n : ℕ => D a u v (N+n))
  have mem (n : ℕ) : D a u v (N+n) ∈ T := ⟨n,rfl⟩
  have ne : T.Nonempty := ⟨_,mem 0⟩
  have up : BddAbove T := ⟨C,by
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (h (N+i) (by omega))).2⟩
  have low : BddBelow T := ⟨-C,by
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (h (N+i) (by omega))).1⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup ne
    (show sSup T - 1/32 < sSup T by linarith)
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt ne
    (show sInf T < sInf T + 1/32 by linarith)
  obtain ⟨r,hr,hr'⟩ := repeatPrefix a u v (N+i)
  obtain ⟨s,hs,hs'⟩ := repeatPrefix a u v (N+j)
  refine ⟨min r s,lt_min hr hs,fun k p h0 hk => ⟨(hits a u v k:ℤ),?_⟩⟩
  have ub := le_csSup up (mem (k+i))
  have lb := csInf_le low (mem (k+j))
  rw [add_left_comm,hr' k p h0 (lt_min_iff.mp hk).1] at ub
  rw [add_left_comm,hs' k p h0 (lt_min_iff.mp hk).2] at lb
  have z : |D a u v k| < 1/32 := abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [Int.cast_natCast,abs_sub_comm]
  exact z

/-- A positive small step. A negative small step can be run almost one lap. -/
lemma tiny {a : ℝ} (ha : Irrational a) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : ℕ, ∃ p : ℤ, 0 < q*a-p ∧ q*a-p < δ := by
  obtain ⟨M,hM,hMd⟩ := Real.exists_nat_pos_inv_lt hd
  let f (k : ℕ) := ⌊Int.fract (k*a) * M⌋₊
  have mp : 0 < (M:ℝ) := by exact_mod_cast hM
  have cl (i : ℕ) : (f i : ℝ) ≤ Int.fract (i*a)*M := Nat.floor_le
    (mul_nonneg (Int.fract_nonneg _) mp.le)
  have ch (i : ℕ) : Int.fract (i*a)*M < (f i : ℝ)+1 := Nat.lt_floor_add_one _
  have maps : Set.MapsTo f (↑(range (M+1))) (↑(range M)) := by
    intro i _
    apply mem_range.mpr
    have z := mul_lt_mul_of_pos_right (Int.fract_lt_one (i*a)) mp
    exact_mod_cast (show (f i : ℝ) < M by linarith [cl i])
  obtain ⟨i,mi,j,mj,hne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range M).card < (range (M+1)).card) maps
  wlog lt : i < j generalizing i j
  · exact this j mj i mi hne.symm eq.symm (by omega)
  let k := j-i
  let z := ⌊j*a⌋-⌊i*a⌋
  have e : (k:ℝ)*a-z = Int.fract (j*a) - Int.fract (i*a) := by
    unfold k z
    rw [Nat.cast_sub lt.le,Int.cast_sub,Int.fract,Int.fract]; ring
  have bound : |k*a-z| < δ := by
    rw [e]
    apply lt_trans _ hMd
    rw [← one_div,lt_div_iff₀ mp,← abs_of_pos mp,← abs_mul]
    have ci := cl i
    have di := ch i
    rw [eq] at ci di
    exact abs_lt.mpr ⟨by linarith [cl j], by linarith [ch j]⟩
  rcases lt_or_gt_of_ne ((ha.natCast_mul (show k ≠ 0 by unfold k; omega)).ne_int z) with l|g
  · let t := (z:ℝ)-k*a
    have tp : 0 < t := sub_pos.mpr l
    have td : t < δ := by unfold t; linarith [(abs_lt.mp bound).1]
    let m := ⌊1/t⌋₊
    have le : (m:ℝ)*t ≤ 1 := (le_div_iff₀ tp).mp (Nat.floor_le (by positivity))
    have gt : 1 < ((m:ℝ)+1)*t := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one _)
    refine ⟨m*k,(m:ℤ)*z-1,?_⟩
    have eqt : ((m*k:ℕ):ℝ)*a-(((m:ℤ)*z-1:ℤ):ℝ) = 1-m*t := by
      unfold t; push_cast; ring
    rw [eqt]
    refine ⟨?_,by linarith⟩
    by_cases mz : m = 0
    · simp [mz]
    · have hn := (ha.natCast_mul (show m*k ≠ 0 from mul_ne_zero mz (by unfold k; omega))).ne_int ((m:ℤ)*z-1)
      exact lt_of_le_of_ne (by linarith) (by intro h; apply hn; linarith)
  · exact ⟨k,z,sub_pos.mpr g,(abs_lt.mp bound).2⟩

lemma rigid (x : ℝ) (h : ∀ n : ℕ, ∃ z : ℤ, |n*x-z| < 1/3) :
    ∃ z : ℤ, x = z := by
  choose b hb using h
  have r (n : ℕ) := abs_lt.mp (hb n)
  have small (z : ℤ) (hz : -1 < (z:ℝ)) (hu : (z:ℝ) < 1) : z = 0 := by
    have hl : -1 < z := by exact_mod_cast hz
    have hr : z < 1 := by exact_mod_cast hu
    omega
  have eq (n : ℕ) : b n = (n:ℤ)*b 1 := by
    induction n with
    | zero =>
      have := r 0
      simp only [Nat.cast_zero,zero_mul] at *
      exact small _ (by linarith) (by linarith)
    | succ n ih =>
      have a := r (n+1)
      have d := r 1
      push_cast at a d
      have e : b (n+1) - b n - b 1 = 0 := by
        apply small <;> push_cast <;> linarith [r n]
      push_cast
      rw [add_mul,one_mul,← ih]
      omega
  refine ⟨b 1,?_⟩
  by_contra bad
  have hp := abs_pos.mpr (sub_ne_zero.mpr bad)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/3) / |x-b 1|)
  have z := (div_lt_iff₀ hp).mp hn
  have t := hb n
  rw [eq n,Int.cast_mul, Int.cast_natCast,← mul_sub, abs_mul, Nat.abs_cast] at t
  linarith

def Test (a L c : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ p : ℤ, 0 ≤ k*a-p → k*a-p < δ →
    ∃ b : ℤ, |k*L-b| < c

lemma halve {a L : ℝ} (ht : Test a L (1/3)) : Test a L (1/6) := by
  obtain ⟨d,hd,H⟩ := ht
  refine ⟨d/2,by positivity,fun k p l u => ?_⟩
  obtain ⟨b,hb⟩ := H k p l (by linarith)
  obtain ⟨z,hz⟩ := H (2*k) (2*p) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hz
  have lo : (-1:ℝ) < z - 2*(b:ℝ) := by linarith [abs_lt.mp hb,abs_lt.mp hz]
  have hi : (z:ℝ) - 2*b < 1 := by linarith [abs_lt.mp hb,abs_lt.mp hz]
  have h1 : -1 < z - 2*b := by exact_mod_cast lo
  have h2 : z - 2*b < 1 := by exact_mod_cast hi
  rw [show z = 2*b by omega] at hz
  push_cast at hz
  exact ⟨b,abs_lt.mpr ⟨by linarith [abs_lt.mp hz],by linarith [abs_lt.mp hz]⟩⟩

theorem force {a L : ℝ} (ha : Irrational a) (ht : Test a L (1/3)) :
    ∃ z b : ℤ, L = (z:ℝ)*a+b := by
  obtain ⟨δ,hd,R⟩ := halve ht
  obtain ⟨q,p,hp,hq⟩ := tiny ha hd
  let t := (q:ℝ)*a-p
  obtain ⟨b,he⟩ := R q p hp.le hq
  let y := (q:ℝ)*L-b
  let c := y/t
  have ct : c*t = y := div_mul_cancel₀ _ hp.ne'
  have ey : |y| < 1/6 := he
  have approx (k : ℕ) (P : ℤ) (g : 0 ≤ (P:ℝ)-k*a) :
      ∃ w : ℤ, |(k:ℝ)*L+c*(P-k*a)-w| < 1/3 := by
    let d := (P:ℝ)-k*a
    let m := ⌈d/t⌉₊
    have pos : 0 < t := hp
    have ml : d ≤ (m:ℝ)*t := (div_le_iff₀ pos).mp (Nat.le_ceil _)
    have mh : (m:ℝ)*t < d+t := by
      have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg g pos.le)) pos
      rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at e
      exact e
    have diff : ((k+m*q:ℕ):ℝ)*a-((P+(m:ℤ)*p:ℤ):ℝ) = m*t-d := by
      unfold d t; push_cast; ring
    obtain ⟨w,hw⟩ := R (k+m*q) (P+(m:ℤ)*p)
      (by rw [diff];linarith) (by rw [diff];linarith [show t < δ from hq])
    have err : |c*(m*t-d)| < 1/6 := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ m*t-d by linarith)]
      have h1 := mul_le_mul_of_nonneg_left (show m*t-d ≤ t by linarith) (abs_nonneg c)
      have h2 : |c| * t = |y| := by rw [← ct,abs_mul,abs_of_pos pos]
      linarith
    refine ⟨w-(m:ℤ)*b,?_⟩
    have eq : (k:ℝ)*L+c*(P-k*a)-((w-(m:ℤ)*b:ℤ):ℝ) =
        (((k+m*q:ℕ):ℝ)*L-w) - c*(m*t-d) := by
      rw [show c*(m*t-d) = m*y-c*d by rw [← ct];ring]
      unfold d y; push_cast;ring
    rw [eq]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  obtain ⟨z,hz⟩ := rigid c (by
    intro n
    obtain ⟨w,hw⟩ := approx 0 n (by simp)
    exact ⟨w,by simpa [mul_comm] using hw⟩)
  have close (k : ℕ) : ∃ w : ℤ, |(k:ℝ)*(L-z*a)-w| < 1/3 := by
    let P := ⌈(k:ℝ)*a⌉
    obtain ⟨w,hw⟩ := approx k P (sub_nonneg.mpr (Int.le_ceil _))
    rw [hz] at hw
    refine ⟨w-z*P,?_⟩
    rw [show (k:ℝ)*(L-z*a)-((w-z*P:ℤ):ℝ) = k*L+z*(P-k*a)-w by push_cast;ring]
    exact hw
  obtain ⟨b',hb'⟩ := rigid _ close
  exact ⟨z,b',by linarith⟩

lemma localTest {a u v : ℝ} (hb : Bounded a u v) : Test a (v-u) (1/3) := by
  obtain ⟨δ,hd,R⟩ := returns hb
  refine ⟨δ,hd,fun k p l u' => ?_⟩
  obtain ⟨b,hb'⟩ := R k p l u'
  exact ⟨b,by linarith⟩

theorem sharp {a c : ℝ} (ha : Irrational a) (hc : 1/3 < c) :
    Test a (1/3) c ∧ ¬ (∃ z b : ℤ, (1:ℝ)/3 = (z:ℝ)*a+b) := by
  constructor
  · refine ⟨1,by norm_num,fun k _ _ _ => ?_⟩
    let b : ℤ := ((k:ℤ)+1)/3
    have l : 3*b ≤ (k:ℤ)+1 := by unfold b; omega
    have u : (k:ℤ) ≤ 3*b+1 := by unfold b; omega
    have l' : 3*(b:ℝ) ≤ k+1 := by exact_mod_cast l
    have u' : (k:ℝ) ≤ 3*b+1 := by exact_mod_cast u
    exact ⟨b,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · rintro ⟨z,b,h⟩
    by_cases hz : z = 0
    · rw [hz,Int.cast_zero,zero_mul,zero_add] at h
      have l : 0 < b := by exact_mod_cast (show 0 < (b:ℝ) by linarith)
      have u : b < 1 := by exact_mod_cast (show (b:ℝ) < 1 by linarith)
      omega
    apply (ha.intCast_mul hz).ne_rat (1/3-b)
    push_cast
    linarith

def W (a x : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, Int.fract (((j:ℝ)+1)*a-x)

lemma diff (a u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) (n : ℕ) :
    D a u v n = W a v n - W a u n := by
  have cut (y x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
      Int.fract (y-x) = Int.fract y-x + (if Int.fract y < x then 1 else 0) := by
    rw [← Int.fract_fract_sub]
    have hy := Int.fract_nonneg y
    have hl := Int.fract_lt_one y
    split
    · rw [← Int.fract_add_one]; exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    · rw [add_zero]; exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  let hit (j : ℕ) := u ≤ Int.fract (((j:ℝ)+1)*a) ∧ Int.fract (((j:ℝ)+1)*a) < v
  have id : (hits a u v n : ℝ) = ∑ j ∈ range n, if hit j then (1:ℝ) else 0 :=
    (sum_boole hit _).symm
  have cn : (n:ℝ)*(v-u) = ∑ _j ∈ range n, (v-u) := by simp [mul_sub]
  rw [D,id,cn,W,W,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [cut _ v (by linarith) hv,cut _ u hu (by linarith)]
  unfold hit
  split_ifs <;> grind

lemma Wstep (a x : ℝ) (n : ℕ) :
    |W a (x+a) n - W a x n| ≤ 1 := by
  let g (i : ℕ) := Int.fract ((i:ℝ)*a-x)
  have eq : W a (x+a) n - W a x n = g 0 - g n := by
    rw [W,W,← sum_sub_distrib,← sum_range_sub' g]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [show ((i:ℝ)+1)*a-(x+a) = i*a-x by ring,Nat.cast_add,Nat.cast_one]
  have h (i) : 0 ≤ g i ∧ g i < 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  rw [eq]
  exact abs_le.mpr ⟨by linarith [h 0,h n],by linarith [h 0,h n]⟩

lemma Wmany (a x : ℝ) (k n : ℕ) :
    |W a (x+k*a) n - W a x n| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (abs_sub_le _ (W a (x+k*a) n) _).trans (by linarith [Wstep a (x+k*a) n])

lemma Wint (a x : ℝ) (b : ℤ) (n : ℕ) : W a (x+b) n = W a x n := by
  simp only [W,← sub_sub,Int.fract_sub_intCast]

theorem erdos_998 {a u v : ℝ} (ha : Irrational a)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Bounded a u v ↔ ∃ z b : ℤ, v-u = (z:ℝ)*a+b := by
  refine ⟨fun hb => force ha (localTest hb),?_⟩
  rintro ⟨z,b,h⟩
  rcases le_total 0 z with le|le
  · refine ⟨z.toNat,0,fun n _ => ?_⟩
    have e : v = u+z.toNat*a+b := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg le];linarith
    rw [diff _ _ _ hu hv huv]
    conv => lhs; arg 1; lhs; arg 2; rw [e]
    rw [Wint]
    exact Wmany a u _ n
  · refine ⟨(-z).toNat,0,fun n _ => ?_⟩
    have e : u = v+(-z).toNat*a+↑(-b) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,Int.cast_neg];linarith
    rw [diff _ _ _ hu hv huv,abs_sub_comm]
    conv => lhs; arg 1; lhs; arg 2; rw [e]
    rw [Wint]
    exact Wmany a v _ n

theorem criterion {a u v : ℝ} (ha : Irrational a)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Bounded a u v ↔ Test a (v-u) (1/3) :=
  ⟨localTest,fun ht => (erdos_998 ha hu hv huv).mpr (force ha ht)⟩

/-- Both endpoints miss the zero orbit, with a uniform discrepancy bound of one. -/
theorem both_endpoints :
    ∃ a u v : ℝ, Irrational a ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      (∀ n : ℕ, |D a u v n| ≤ 1) ∧ (¬ ∃ z : ℤ, u = Int.fract ((z:ℝ)*a)) ∧
      (¬ ∃ z : ℤ, v = Int.fract ((z:ℝ)*a)) := by
  let a := Real.sqrt 2 - 1
  have ia : Irrational a := by simpa [a] using irrational_sqrt_two.sub_intCast 1
  have hp := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  have h0 : 0 < a := by unfold a; nlinarith
  have h1 : 1/4+a < 1 := by unfold a; nlinarith
  have off : ¬ ∃ z : ℤ, (1:ℝ)/4 = Int.fract ((z:ℝ)*a) := by
    rintro ⟨z,hz⟩
    by_cases h : z = 0
    · norm_num [h] at hz
    apply (ia.intCast_mul h).ne_rat (1/4+⌊(z:ℝ)*a⌋)
    rw [Int.fract] at hz
    push_cast
    linarith
  refine ⟨a,1/4,1/4+a,ia,by norm_num,by linarith,h1,?_,off,?_⟩
  · intro n
    rw [diff _ _ _ (by norm_num) h1.le (by linarith)]
    exact Wstep a (1/4) n
  · rintro ⟨z,hz⟩
    by_cases h : z - 1 = 0
    · have e : z = 1 := by omega
      rw [e,Int.cast_one,one_mul,Int.fract_eq_self.mpr ⟨h0.le,by linarith⟩] at hz
      linarith
    apply (ia.intCast_mul h).ne_rat (1/4+⌊(z:ℝ)*a⌋)
    rw [Int.fract] at hz
    push_cast
    linarith

/-- Literal endpoint implication fails even for an interior interval. -/
theorem endpoints_false :
    ∃ a u v : ℝ, Irrational a ∧ 0 < u ∧ u < v ∧ v < 1 ∧ Bounded a u v ∧
      ¬ ∃ z : ℤ, u = Int.fract ((z:ℝ)*a) := by
  obtain ⟨a,u,v,ha,hu,huv,hv,h,hoff,_⟩ := both_endpoints
  exact ⟨a,u,v,ha,hu,huv,hv,⟨1,0,fun n _ => h n⟩,hoff⟩

/-- The test at a prescribed right-hand window and tolerance. -/
def Window (a L δ c : ℝ) : Prop :=
  ∀ k : ℕ, Int.fract (k*a) < δ → ∃ w : ℤ, |(k:ℝ)*L-w| < c

lemma reach {a s t : ℝ} (ha : Irrational a) (p : 0 < s)
    (l : s < t) (u : t ≤ 1) :
    ∃ k : ℕ, s ≤ Int.fract (k*a) ∧ Int.fract (k*a) < t := by
  obtain ⟨q,b,pb,hb⟩ := tiny ha (sub_pos.mpr l)
  let β := (q:ℝ)*a-b
  let m := ⌈s/β⌉₊
  have pos : 0 < β := pb
  have small : β < t-s := hb
  have ml : s ≤ (m:ℝ)*β := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have mu : (m:ℝ)*β < t := by
    have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg p.le pos.le)) pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at e
    linarith
  refine ⟨m*q,?_⟩
  have h : ((m*q:ℕ):ℝ)*a-(((m:ℤ)*b:ℤ):ℝ) = m*β := by unfold β; push_cast; ring
  have eq := congrArg Int.fract h
  rw [Int.fract_sub_intCast,Int.fract_eq_self.mpr (show 0 ≤ (m:ℝ)*β ∧ (m:ℝ)*β < 1 by
    constructor <;> linarith)] at eq
  rw [eq]
  exact ⟨ml,mu⟩

lemma offset {a L : ℝ} (z b : ℤ) (e : L = (z:ℝ)*a+b) (k : ℕ) :
    ∃ j : ℤ, |(k:ℝ)*L-j| = |(z:ℝ)| * Int.fract (k*a) := by
  refine ⟨z*⌊(k:ℝ)*a⌋+(k:ℤ)*b,?_⟩
  rw [show (k:ℝ)*L-((z*⌊(k:ℝ)*a⌋+(k:ℤ)*b:ℤ):ℝ) = z*Int.fract (k*a) by
    rw [e,Int.fract];push_cast;ring,abs_mul,abs_of_nonneg (Int.fract_nonneg ((k:ℝ)*a))]

theorem window_iff {a L δ c : ℝ} (ha : Irrational a) (hd : 0 < δ)
    (pc : 0 < c) (hc : c ≤ 1/3) :
    Window a L δ c ↔ ∃ z b : ℤ, L = (z:ℝ)*a+b ∧ |(z:ℝ)| * δ ≤ c := by
  constructor
  · intro test
    have H : Test a L (1/3) := by
      refine ⟨min δ 1,by positivity,fun k p l u => ?_⟩
      obtain ⟨ud,u1⟩ := lt_min_iff.mp u
      have eq := Int.fract_eq_self.mpr (And.intro l u1)
      rw [Int.fract_sub_intCast] at eq
      obtain ⟨w,hw⟩ := test k (by rw [eq]; exact ud)
      exact ⟨w,hw.trans_le hc⟩
    obtain ⟨z,b,e⟩ := force ha H
    refine ⟨z,b,e,?_⟩
    by_contra! bad
    let Z : ℝ := |(z:ℝ)|
    change c < Z*δ at bad
    have ne : z ≠ 0 := by
      intro f; simp [Z,f] at bad; linarith
    have one : 1 ≤ Z := by
      unfold Z
      exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr ne; omega)
    have pos : 0 < Z := by linarith
    have p : 0 < c/Z := by positivity
    have l : c/Z < min δ (2*c/Z) :=
      lt_min ((div_lt_iff₀ pos).mpr (by linarith)) (by gcongr;linarith)
    have u : min δ (2*c/Z) ≤ 1 := min_le_of_right_le ((div_le_iff₀ pos).mpr (by linarith))
    obtain ⟨k,kl,ku⟩ := reach ha p l u
    obtain ⟨kd,k2⟩ := lt_min_iff.mp ku
    have low := (div_le_iff₀ pos).mp kl
    have high := (lt_div_iff₀ pos).mp k2
    obtain ⟨w,hw⟩ := test k kd
    obtain ⟨j,hj⟩ := offset z b e k
    change |(k:ℝ)*L-j| = Z*_ at hj
    have eq : w-j = 0 := by
      have ht : |((w-j:ℤ):ℝ)| < 1 := by
        rw [Int.cast_sub]
        have t := abs_sub_le (w:ℝ) (k*L) j
        rw [abs_sub_comm (w:ℝ) (k*L)] at t
        linarith
      have : |w-j| < (1:ℤ) := by exact_mod_cast ht
      have := abs_lt.mp this; omega
    rw [show w=j by omega] at hw
    linarith
  · rintro ⟨z,b,e,bound⟩ k hk
    obtain ⟨j,hj⟩ := offset z b e k
    refine ⟨j,?_⟩
    rw [hj]
    rcases (abs_nonneg (z:ℝ)).eq_or_lt with h|h
    · rw [← h,zero_mul];exact pc
    exact (mul_lt_mul_of_pos_left hk h).trans_le bound

theorem discrepancy_of_window {a u v δ c : ℝ} (ha : Irrational a)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) (hd : 0 < δ)
    (pc : 0 < c) (hc : c ≤ 1/3) (test : Window a (v-u) δ c) (n : ℕ) :
    |D a u v n| ≤ c/δ := by
  obtain ⟨z,b,h,hz⟩ := (window_iff ha hd pc hc).mp test
  apply le_trans _ ((le_div_iff₀ hd).mpr hz)
  rcases le_total 0 z with le|le
  · rw [abs_of_nonneg (show (0:ℝ) ≤ z by exact_mod_cast le),← Int.toNat_of_nonneg le, Int.cast_natCast]
    have e : v = u+z.toNat*a+b := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg le];linarith
    rw [diff _ _ _ hu hv huv]
    conv => lhs; arg 1; lhs; arg 2; rw [e]
    rw [Wint]
    exact Wmany a u _ n
  · rw [abs_of_nonpos (show (z:ℝ) ≤ 0 by exact_mod_cast le),← Int.cast_neg,← Int.toNat_of_nonneg (show 0 ≤ -z by omega),Int.cast_natCast]
    have e : u = v+(-z).toNat*a+↑(-b) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,Int.cast_neg];linarith
    rw [diff _ _ _ hu hv huv,abs_sub_comm]
    conv => lhs; arg 1; lhs; arg 2; rw [e]
    rw [Wint]
    exact Wmany a v _ n

end Book998
end
#print axioms Book998.erdos_998
#print axioms Book998.endpoints_false
#print axioms Book998.both_endpoints
#print axioms Book998.sharp
#print axioms Book998.criterion
#print axioms Book998.window_iff
#print axioms Book998.discrepancy_of_window
