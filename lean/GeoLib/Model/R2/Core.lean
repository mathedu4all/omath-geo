import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import GeoLib.Basic
import GeoLib.Predicates
import GeoLib.Builtins
import GeoLib.Statements

/-!
# GeoLib.Model.R2.Core — Concrete `ℝ × ℝ` Coordinate Model & `EuclidGeom (ℝ × ℝ)` Instance

Constructs the standard Euclidean plane `R2 := ℝ × ℝ` with:
- Canonical normal-form lines (`CanonLine` with unit normal in the strict upper half-circle)
  and `LineR2 := Option CanonLine` (`none` for degenerate `lineOf A A`), giving propositional
  uniqueness `line_eq_of_onLine` without quotients.
- Canonical unit-direction rays (`RayR2 := Option CanonRay`).
- Positive-radius circles (`CircleR2`).
- Affine similarities (`Similarity2D` with positive scale, unit rotation, orientation flag, shift).
- All 67 predicates and 11 metric functions, instantiating `EuclidGeom (ℝ × ℝ)`.

Zero global `axiom`s, zero `sorry`s, and never imported by the theorem library layer (`GeoLib.lean`).
-/

namespace GeoLib.Model.R2

set_option linter.dupNamespace false in
abbrev R2 := ℝ × ℝ

-- ── 1. Vector algebra on ℝ × ℝ ───────────────────────────────────────────────

def vsub (A B : R2) : R2 := (A.1 - B.1, A.2 - B.2)
def vadd (A B : R2) : R2 := (A.1 + B.1, A.2 + B.2)
def vsmul (t : ℝ) (v : R2) : R2 := (t * v.1, t * v.2)
def vdot (u v : R2) : ℝ := u.1 * v.1 + u.2 * v.2
def vcross (u v : R2) : ℝ := u.1 * v.2 - u.2 * v.1
def normSq (v : R2) : ℝ := v.1 ^ 2 + v.2 ^ 2
noncomputable def vnorm (v : R2) : ℝ := Real.sqrt (normSq v)
noncomputable def distR2 (A B : R2) : ℝ := vnorm (vsub A B)
noncomputable def midpt (A B : R2) : R2 := ((A.1 + B.1) / 2, (A.2 + B.2) / 2)

lemma normSq_nonneg (v : R2) : 0 ≤ normSq v := by
  unfold normSq; positivity

lemma normSq_eq_zero {v : R2} : normSq v = 0 ↔ v = (0, 0) := by
  unfold normSq
  constructor
  · intro h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext h1 h2
  · rintro rfl; simp

lemma normSq_pos_of_ne {v : R2} (h : v ≠ (0, 0)) : 0 < normSq v :=
  lt_of_le_of_ne (normSq_nonneg v) (fun heq => h (normSq_eq_zero.mp heq.symm))

lemma vsub_eq_zero {A B : R2} : vsub A B = (0, 0) ↔ A = B := by
  unfold vsub
  constructor
  · intro h
    have h1 : A.1 - B.1 = 0 := congrArg Prod.fst h
    have h2 : A.2 - B.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl; simp

lemma vsub_ne_zero {A B : R2} (h : A ≠ B) : vsub A B ≠ (0, 0) :=
  fun heq => h (vsub_eq_zero.mp heq)

lemma vnorm_nonneg (v : R2) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_sq (v : R2) : (vnorm v) ^ 2 = normSq v :=
  Real.sq_sqrt (normSq_nonneg v)

lemma vnorm_pos_of_ne {v : R2} (h : v ≠ (0, 0)) : 0 < vnorm v :=
  Real.sqrt_pos.mpr (normSq_pos_of_ne h)

lemma vnorm_eq_zero {v : R2} : vnorm v = 0 ↔ v = (0, 0) := by
  unfold vnorm
  rw [Real.sqrt_eq_zero (normSq_nonneg v), normSq_eq_zero]

lemma vnorm_smul (t : ℝ) (v : R2) : vnorm (vsmul t v) = |t| * vnorm v := by
  unfold vnorm normSq vsmul
  have h : (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

lemma distR2_nonneg (A B : R2) : 0 ≤ distR2 A B := vnorm_nonneg _

lemma distR2_comm (A B : R2) : distR2 A B = distR2 B A := by
  unfold distR2 vnorm normSq vsub
  congr 1; ring

lemma distR2_self (A : R2) : distR2 A A = 0 := by
  unfold distR2 vnorm normSq vsub; simp

lemma distR2_pos_of_ne {A B : R2} (h : A ≠ B) : 0 < distR2 A B :=
  vnorm_pos_of_ne (vsub_ne_zero h)

lemma distR2_eq_zero {A B : R2} : distR2 A B = 0 ↔ A = B := by
  unfold distR2; rw [vnorm_eq_zero, vsub_eq_zero]

lemma distR2_sq (A B : R2) : (distR2 A B) ^ 2 = (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 :=
  vnorm_sq (vsub A B)

lemma lagrange_id (u v : R2) :
    (vdot u v) ^ 2 + (vcross u v) ^ 2 = normSq u * normSq v := by
  unfold vdot vcross normSq; ring

lemma cauchy_schwarz_sq (u v : R2) :
    (vdot u v) ^ 2 ≤ normSq u * normSq v := by
  nlinarith [lagrange_id u v, sq_nonneg (vcross u v)]

lemma vdot_abs_le (u v : R2) : |vdot u v| ≤ vnorm u * vnorm v := by
  have hsq : |vdot u v| ^ 2 ≤ (vnorm u * vnorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vnorm_sq, vnorm_sq]
    exact cauchy_schwarz_sq u v
  have hnn : 0 ≤ vnorm u * vnorm v := mul_nonneg (vnorm_nonneg u) (vnorm_nonneg v)
  nlinarith [abs_nonneg (vdot u v)]

lemma vdot_comm (u v : R2) : vdot u v = vdot v u := by
  unfold vdot; ring

lemma vcross_antisymm (u v : R2) : vcross u v = -vcross v u := by
  unfold vcross; ring

-- ── 2. Canonical normal-form lines (`LineR2 := Option CanonLine`) ────────────

/-- Canonical affine line `nx * x + ny * y = c` with unit normal in the strict upper half-circle. -/
@[ext]
structure CanonLine where
  nx : ℝ
  ny : ℝ
  c : ℝ
  unit : nx ^ 2 + ny ^ 2 = 1
  canon : 0 < ny ∨ (ny = 0 ∧ 0 < nx)

abbrev LineR2 := Option CanonLine

def evalLine (l : CanonLine) (P : R2) : ℝ := l.nx * P.1 + l.ny * P.2 - l.c

/-- Build canonical line from any non-zero normal `(a, b)` and offset `c0` (`a*x + b*y = c0`). -/
noncomputable def mkCanonLine (a b c0 : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) : CanonLine :=
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hne with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  if h : 0 < b ∨ (b = 0 ∧ 0 < a) then
    { nx := a / r
      ny := b / r
      c := c0 / r
      unit := by field_simp [hr_ne]; linarith
      canon := by
        rcases h with hb | ⟨hb, ha⟩
        · exact Or.inl (div_pos hb hr_pos)
        · exact Or.inr ⟨by simp [hb], div_pos ha hr_pos⟩ }
  else
    { nx := -a / r
      ny := -b / r
      c := -c0 / r
      unit := by field_simp [hr_ne]; linarith
      canon := by
        push_neg at h
        rcases lt_or_eq_of_le h.1 with hb | hb
        · exact Or.inl (div_pos (by linarith) hr_pos)
        · have ha : a < 0 := by
            have hle := h.2 hb
            rcases hne with hane | hbne
            · exact lt_of_le_of_ne hle hane
            · exact absurd hb hbne
          exact Or.inr ⟨by simp [hb], div_pos (by linarith) hr_pos⟩ }

lemma evalLine_mkCanonLine (a b c0 : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) (P : R2) :
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    evalLine (mkCanonLine a b c0 hne) P =
      if 0 < b ∨ (b = 0 ∧ 0 < a) then (a * P.1 + b * P.2 - c0) / r
      else -(a * P.1 + b * P.2 - c0) / r := by
  dsimp only [mkCanonLine, evalLine]
  split_ifs <;> ring

lemma evalLine_mkCanonLine_eq_zero {a b c0 : ℝ} {hne : a ≠ 0 ∨ b ≠ 0} {P : R2} :
    evalLine (mkCanonLine a b c0 hne) P = 0 ↔ a * P.1 + b * P.2 = c0 := by
  have hr_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by
    apply Real.sqrt_pos.mpr
    rcases hne with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have hr_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := ne_of_gt hr_pos
  rw [evalLine_mkCanonLine]
  split_ifs
  · rw [div_eq_zero_iff]
    simp [hr_ne, neg_eq_zero, sub_eq_zero, eq_comm]
  · rw [div_eq_zero_iff]
    simp [hr_ne, neg_eq_zero, sub_eq_zero, eq_comm]

noncomputable def canonLineOf (A B : R2) (hne : A ≠ B) : CanonLine :=
  have hnz : -(B.2 - A.2) ≠ 0 ∨ (B.1 - A.1) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    exact Prod.ext (by linarith) (by linarith)
  mkCanonLine (-(B.2 - A.2)) (B.1 - A.1) (-(B.2 - A.2) * A.1 + (B.1 - A.1) * A.2) hnz

noncomputable def lineOfR2 (A B : R2) : LineR2 :=
  if h : A = B then none else some (canonLineOf A B h)

def onLineR2 (P : R2) : LineR2 → Prop
  | none => False
  | some l => evalLine l P = 0

lemma canonLine_normal_eq_of_perp {l1 l2 : CanonLine}
    {dx dy : ℝ} (hnz : dx ≠ 0 ∨ dy ≠ 0)
    (h1 : l1.nx * dx + l1.ny * dy = 0)
    (h2 : l2.nx * dx + l2.ny * dy = 0) :
    l1.nx = l2.nx ∧ l1.ny = l2.ny := by
  have hcross : l1.nx * l2.ny - l1.ny * l2.nx = 0 := by
    rcases hnz with hdx | hdy
    · have : (l1.nx * l2.ny - l1.ny * l2.nx) * dx = 0 := by
        linear_combination l2.ny * h1 - l1.ny * h2
      exact (mul_eq_zero.mp this).resolve_right hdx
    · have : (l1.nx * l2.ny - l1.ny * l2.nx) * dy = 0 := by
        linear_combination l1.nx * h2 - l2.nx * h1
      exact (mul_eq_zero.mp this).resolve_right hdy
  have hdot_sq : (l1.nx * l2.nx + l1.ny * l2.ny) ^ 2 = 1 := by
    have hlag : (l1.nx * l2.nx + l1.ny * l2.ny) ^ 2 + (l1.nx * l2.ny - l1.ny * l2.nx) ^ 2 =
        (l1.nx ^ 2 + l1.ny ^ 2) * (l2.nx ^ 2 + l2.ny ^ 2) := by ring
    rw [hcross, l1.unit, l2.unit] at hlag
    nlinarith
  have hdot : l1.nx * l2.nx + l1.ny * l2.ny = 1 ∨ l1.nx * l2.nx + l1.ny * l2.ny = -1 :=
    sq_eq_one_iff.mp hdot_sq
  rcases hdot with hpos | hneg
  · have hx : l1.nx - l2.nx = 0 := by
      have : (l1.nx - l2.nx) ^ 2 + (l1.ny - l2.ny) ^ 2 = 0 := by
        linear_combination l1.unit + l2.unit - 2 * hpos
      nlinarith [sq_nonneg (l1.nx - l2.nx), sq_nonneg (l1.ny - l2.ny)]
    have hy : l1.ny - l2.ny = 0 := by
      have : (l1.nx - l2.nx) ^ 2 + (l1.ny - l2.ny) ^ 2 = 0 := by
        linear_combination l1.unit + l2.unit - 2 * hpos
      nlinarith [sq_nonneg (l1.nx - l2.nx), sq_nonneg (l1.ny - l2.ny)]
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have hx : l1.nx + l2.nx = 0 := by
      have : (l1.nx + l2.nx) ^ 2 + (l1.ny + l2.ny) ^ 2 = 0 := by
        linear_combination l1.unit + l2.unit + 2 * hneg
      nlinarith [sq_nonneg (l1.nx + l2.nx), sq_nonneg (l1.ny + l2.ny)]
    have hy : l1.ny + l2.ny = 0 := by
      have : (l1.nx + l2.nx) ^ 2 + (l1.ny + l2.ny) ^ 2 = 0 := by
        linear_combination l1.unit + l2.unit + 2 * hneg
      nlinarith [sq_nonneg (l1.nx + l2.nx), sq_nonneg (l1.ny + l2.ny)]
    rcases l1.canon with h1y | ⟨h1y, h1x⟩ <;> rcases l2.canon with h2y | ⟨h2y, h2x⟩ <;> linarith

lemma evalLine_canonLineOf_left {A B : R2} (h : A ≠ B) :
    evalLine (canonLineOf A B h) A = 0 := by
  unfold canonLineOf
  rw [evalLine_mkCanonLine_eq_zero]

lemma evalLine_canonLineOf_right {A B : R2} (h : A ≠ B) :
    evalLine (canonLineOf A B h) B = 0 := by
  unfold canonLineOf
  rw [evalLine_mkCanonLine_eq_zero]; ring

lemma canonLine_eq_of_onLine {l : CanonLine} {A B : R2}
    (hA : evalLine l A = 0) (hB : evalLine l B = 0) (hne : A ≠ B) :
    l = canonLineOf A B hne := by
  have hA2 := evalLine_canonLineOf_left hne
  have hB2 := evalLine_canonLineOf_right hne
  have hnz : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 := by
    by_contra h; push_neg at h
    exact hne (Prod.ext (by linarith) (by linarith))
  have h1 : l.nx * (B.1 - A.1) + l.ny * (B.2 - A.2) = 0 := by
    unfold evalLine at hA hB; linear_combination hB - hA
  have h2 : (canonLineOf A B hne).nx * (B.1 - A.1) + (canonLineOf A B hne).ny * (B.2 - A.2) = 0 := by
    unfold evalLine at hA2 hB2; linear_combination hB2 - hA2
  obtain ⟨hnx, hny⟩ := canonLine_normal_eq_of_perp hnz h1 h2
  have hc : l.c = (canonLineOf A B hne).c := by
    unfold evalLine at hA hA2
    rw [hnx, hny] at hA
    linarith
  exact CanonLine.ext hnx hny hc

lemma line_eq_of_onLine_R2 {L : LineR2} {A B : R2}
    (hA : onLineR2 A L) (hB : onLineR2 B L) (hne : A ≠ B) :
    L = lineOfR2 A B := by
  cases L with
  | none => exact False.elim hA
  | some l =>
    unfold lineOfR2
    rw [dif_neg hne]
    exact congrArg some (canonLine_eq_of_onLine hA hB hne)

lemma lineOfR2_comm (A B : R2) : lineOfR2 A B = lineOfR2 B A := by
  by_cases h : A = B
  · subst h; rfl
  · have h' : B ≠ A := Ne.symm h
    unfold lineOfR2
    rw [dif_neg h, dif_neg h']
    exact congrArg some (canonLine_eq_of_onLine (evalLine_canonLineOf_right h) (evalLine_canonLineOf_left h) h')

lemma evalLine_canonLineOf_formula {A B P : R2} (h : A ≠ B) :
    let l := canonLineOf A B h
    evalLine l P = (if 0 < B.1 - A.1 ∨ (B.1 - A.1 = 0 ∧ -(B.2 - A.2) > 0) then 1 else -1) *
      (vcross (vsub B A) (vsub P A) / distR2 A B) := by
  dsimp only [canonLineOf, vcross, vsub, distR2, vnorm, normSq]
  rw [evalLine_mkCanonLine]
  have hsq : (-(B.2 - A.2)) ^ 2 + (B.1 - A.1) ^ 2 = (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 := by ring
  rw [hsq]
  split_ifs <;> ring

lemma evalLine_canonLineOf_eq_zero_iff {A B P : R2} (h : A ≠ B) :
    evalLine (canonLineOf A B h) P = 0 ↔ vcross (vsub B A) (vsub P A) = 0 := by
  rw [evalLine_canonLineOf_formula h]
  have hd : distR2 A B ≠ 0 := ne_of_gt (distR2_pos_of_ne h)
  split_ifs <;> simp [hd]

-- ── 3. Canonical rays (`RayR2 := Option CanonRay`) ───────────────────────────

@[ext]
structure CanonRay where
  ox : ℝ
  oy : ℝ
  dx : ℝ
  dy : ℝ
  unit : dx ^ 2 + dy ^ 2 = 1

abbrev RayR2 := Option CanonRay

noncomputable def rayOfR2 (A B : R2) : RayR2 :=
  if h : A = B then none
  else
    let r := distR2 A B
    have hr_ne : r ≠ 0 := ne_of_gt (distR2_pos_of_ne h)
    some
      { ox := A.1
        oy := A.2
        dx := (B.1 - A.1) / r
        dy := (B.2 - A.2) / r
        unit := by
          have hsq : r ^ 2 = (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 := distR2_sq A B
          field_simp [hr_ne]
          linarith }

noncomputable def rayToLineR2 : RayR2 → LineR2
  | none => none
  | some r => lineOfR2 (r.ox, r.oy) (r.ox + r.dx, r.oy + r.dy)

def onRayR2 (P : R2) : RayR2 → Prop
  | none => False
  | some r => ∃ t : ℝ, 0 ≤ t ∧ P = (r.ox + t * r.dx, r.oy + t * r.dy)

-- ── 4. Positive-radius circles (`CircleR2`) ──────────────────────────────────

@[ext]
structure CircleR2 where
  center : R2
  radius : ℝ
  radius_pos : 0 < radius

def onCircleR2 (P : R2) (W : CircleR2) : Prop := distR2 P W.center = W.radius
def inCircleR2 (P : R2) (W : CircleR2) : Prop := distR2 P W.center < W.radius
def outCircleR2 (P : R2) (W : CircleR2) : Prop := distR2 P W.center > W.radius

-- ── 5. Affine similarities (`Similarity2D`) ──────────────────────────────────

/-- 2D affine similarity: `P ↦ scale * Rot(Refl(P)) + shift` with `scale > 0`. -/
@[ext]
structure Similarity2D where
  scale : ℝ
  scale_pos : 0 < scale
  rc : ℝ
  rs : ℝ
  rot_unit : rc ^ 2 + rs ^ 2 = 1
  refl : Bool
  tx : ℝ
  ty : ℝ

def Similarity2D.apply (T : Similarity2D) (P : R2) : R2 :=
  let py := if T.refl then -P.2 else P.2
  (T.scale * (T.rc * P.1 - T.rs * py) + T.tx,
   T.scale * (T.rs * P.1 + T.rc * py) + T.ty)

lemma Similarity2D.dist_apply (T : Similarity2D) (P Q : R2) :
    distR2 (T.apply P) (T.apply Q) = T.scale * distR2 P Q := by
  unfold distR2 vnorm normSq vsub Similarity2D.apply
  cases h : T.refl <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hsq :
        (T.scale * (T.rc * P.1 - T.rs * P.2) + T.tx - (T.scale * (T.rc * Q.1 - T.rs * Q.2) + T.tx)) ^ 2 +
        (T.scale * (T.rs * P.1 + T.rc * P.2) + T.ty - (T.scale * (T.rs * Q.1 + T.rc * Q.2) + T.ty)) ^ 2 =
        T.scale ^ 2 * ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by
      have hu := T.rot_unit
      linear_combination ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * T.scale ^ 2 * hu
    rw [hsq, Real.sqrt_mul (sq_nonneg T.scale), Real.sqrt_sq (le_of_lt T.scale_pos)]
  · have hsq :
        (T.scale * (T.rc * P.1 - T.rs * -P.2) + T.tx - (T.scale * (T.rc * Q.1 - T.rs * -Q.2) + T.tx)) ^ 2 +
        (T.scale * (T.rs * P.1 + T.rc * -P.2) + T.ty - (T.scale * (T.rs * Q.1 + T.rc * -Q.2) + T.ty)) ^ 2 =
        T.scale ^ 2 * ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) := by
      have hu := T.rot_unit
      linear_combination ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * T.scale ^ 2 * hu
    rw [hsq, Real.sqrt_mul (sq_nonneg T.scale), Real.sqrt_sq (le_of_lt T.scale_pos)]

lemma Similarity2D.apply_injective (T : Similarity2D) {P Q : R2} (h : T.apply P = T.apply Q) :
    P = Q := by
  have hd : distR2 (T.apply P) (T.apply Q) = 0 := by rw [h, distR2_self]
  rw [T.dist_apply] at hd
  have h0 : distR2 P Q = 0 := (mul_eq_zero.mp hd).resolve_left (ne_of_gt T.scale_pos)
  exact distR2_eq_zero.mp h0

lemma Similarity2D.vdot_apply (T : Similarity2D) (A B C D : R2) :
    vdot (vsub (T.apply A) (T.apply B)) (vsub (T.apply C) (T.apply D)) =
      T.scale ^ 2 * vdot (vsub A B) (vsub C D) := by
  unfold vdot vsub Similarity2D.apply
  have hu := T.rot_unit
  cases T.refl <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linear_combination T.scale ^ 2 * ((A.1 - B.1) * (C.1 - D.1) + (A.2 - B.2) * (C.2 - D.2)) * hu
  · linear_combination T.scale ^ 2 * ((A.1 - B.1) * (C.1 - D.1) + (A.2 - B.2) * (C.2 - D.2)) * hu

lemma Similarity2D.vcross_apply (T : Similarity2D) (A B C D : R2) :
    vcross (vsub (T.apply A) (T.apply B)) (vsub (T.apply C) (T.apply D)) =
      (if T.refl then -1 else 1) * T.scale ^ 2 * vcross (vsub A B) (vsub C D) := by
  unfold vcross vsub Similarity2D.apply
  have hu := T.rot_unit
  cases T.refl <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linear_combination T.scale ^ 2 * ((A.1 - B.1) * (C.2 - D.2) - (A.2 - B.2) * (C.1 - D.1)) * hu
  · linear_combination -(T.scale ^ 2 * ((A.1 - B.1) * (C.2 - D.2) - (A.2 - B.2) * (C.1 - D.1))) * hu

/-- Image of a canonical line under `T`: transform two canonical points `c*n` and `c*n + (-ny, nx)`. -/
noncomputable def Similarity2D.applyLine (T : Similarity2D) : LineR2 → LineR2
  | none => none
  | some l =>
    let P0 : R2 := (l.c * l.nx, l.c * l.ny)
    let P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
    lineOfR2 (T.apply P0) (T.apply P1)

def Similarity2D.applyCircle (T : Similarity2D) (W : CircleR2) : CircleR2 :=
  { center := T.apply W.center
    radius := T.scale * W.radius
    radius_pos := mul_pos T.scale_pos W.radius_pos }

/-- Composition `T1 ∘ T2` in closed form. -/
def Similarity2D.comp (T1 T2 : Similarity2D) : Similarity2D :=
  let s2 := if T1.refl then -T2.rs else T2.rs
  let c2 := T2.rc
  let ty2 := if T1.refl then -T2.ty else T2.ty
  { scale := T1.scale * T2.scale
    scale_pos := mul_pos T1.scale_pos T2.scale_pos
    rc := T1.rc * c2 - T1.rs * s2
    rs := T1.rs * c2 + T1.rc * s2
    rot_unit := by
      have h1 := T1.rot_unit
      have h2 := T2.rot_unit
      dsimp only [s2, c2]
      split_ifs
      · linear_combination (T2.rc ^ 2 + T2.rs ^ 2) * h1 + h2
      · linear_combination (T2.rc ^ 2 + T2.rs ^ 2) * h1 + h2
    refl := xor T1.refl T2.refl
    tx := T1.scale * (T1.rc * T2.tx - T1.rs * ty2) + T1.tx
    ty := T1.scale * (T1.rs * T2.tx + T1.rc * ty2) + T1.ty }

lemma Similarity2D.apply_comp (T1 T2 : Similarity2D) (P : R2) :
    (T1.comp T2).apply P = T1.apply (T2.apply P) := by
  cases T1 with | mk s1 hs1 c1 r1 hu1 rf1 x1 y1 =>
  cases T2 with | mk s2 hs2 c2 r2 hu2 rf2 x2 y2 =>
  cases rf1 <;> cases rf2 <;> simp [Similarity2D.comp, Similarity2D.apply] <;> constructor <;> ring

noncomputable def Similarity2D.inv (T : Similarity2D) : Similarity2D :=
  let s := 1 / T.scale
  if h : T.refl then
    { scale := s
      scale_pos := div_pos one_pos T.scale_pos
      rc := T.rc
      rs := T.rs
      rot_unit := T.rot_unit
      refl := true
      tx := -s * (T.rc * T.tx + T.rs * T.ty)
      ty := -s * (T.rs * T.tx - T.rc * T.ty) }
  else
    { scale := s
      scale_pos := div_pos one_pos T.scale_pos
      rc := T.rc
      rs := -T.rs
      rot_unit := by linarith [T.rot_unit]
      refl := false
      tx := -s * (T.rc * T.tx + T.rs * T.ty)
      ty := s * (T.rs * T.tx - T.rc * T.ty) }

lemma Similarity2D.apply_inv_left (T : Similarity2D) (P : R2) :
    T.inv.apply (T.apply P) = P := by
  unfold Similarity2D.inv Similarity2D.apply
  have hs : T.scale ≠ 0 := ne_of_gt T.scale_pos
  have hu := T.rot_unit
  cases h : T.refl <;> simp [h] <;> apply Prod.ext
  · field_simp [hs]
    linear_combination T.scale * P.1 * hu
  · field_simp [hs]
    linear_combination T.scale * P.2 * hu
  · field_simp [hs]
    linear_combination T.scale * P.1 * hu
  · field_simp [hs]
    linear_combination T.scale * P.2 * hu

lemma Similarity2D.applyLine_eq_of_onLine (T : Similarity2D) {l : CanonLine} {A B : R2}
    (hA : evalLine l A = 0) (hB : evalLine l B = 0) (hne : A ≠ B) :
    T.applyLine (some l) = lineOfR2 (T.apply A) (T.apply B) := by
  have hTA : T.apply A ≠ T.apply B := fun heq => hne (T.apply_injective heq)
  unfold Similarity2D.applyLine
  set P0 : R2 := (l.c * l.nx, l.c * l.ny)
  set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
  have hP01 : P0 ≠ P1 := by
    intro heq
    have h1 : l.ny = 0 := by
      have := congrArg Prod.fst heq; dsimp [P0, P1] at this; linarith
    have h2 : l.nx = 0 := by
      have := congrArg Prod.snd heq; dsimp [P0, P1] at this; linarith
    have hu := l.unit; rw [h1, h2] at hu; norm_num at hu
  have hTP : T.apply P0 ≠ T.apply P1 := fun heq => hP01 (T.apply_injective heq)
  have hcol0 : vcross (vsub B A) (vsub P0 A) = 0 := by
    unfold evalLine at hA hB
    unfold vcross vsub P0
    have hu := l.unit
    have h1 : l.nx * (B.1 - A.1) + l.ny * (B.2 - A.2) = 0 := by linarith
    have h2 : l.nx * (l.c * l.nx - A.1) + l.ny * (l.c * l.ny - A.2) = 0 := by
      linear_combination l.c * hu - hA
    have hnxny : l.nx ≠ 0 ∨ l.ny ≠ 0 := by
      by_contra hc; push_neg at hc; rw [hc.1, hc.2] at hu; norm_num at hu
    rcases hnxny with hnx | hny
    · have : l.nx * ((B.1 - A.1) * (l.c * l.ny - A.2) - (B.2 - A.2) * (l.c * l.nx - A.1)) = 0 := by
        linear_combination (l.c * l.ny - A.2) * h1 - (B.2 - A.2) * h2
      exact (mul_eq_zero.mp this).resolve_left hnx
    · have : l.ny * ((B.1 - A.1) * (l.c * l.ny - A.2) - (B.2 - A.2) * (l.c * l.nx - A.1)) = 0 := by
        linear_combination (B.1 - A.1) * h2 - (l.c * l.nx - A.1) * h1
      exact (mul_eq_zero.mp this).resolve_left hny
  have hcol1 : vcross (vsub B A) (vsub P1 A) = 0 := by
    unfold evalLine at hA hB
    unfold vcross vsub P1
    have hu := l.unit
    have h1 : l.nx * (B.1 - A.1) + l.ny * (B.2 - A.2) = 0 := by linarith
    have h2 : l.nx * (l.c * l.nx - l.ny - A.1) + l.ny * (l.c * l.ny + l.nx - A.2) = 0 := by
      linear_combination l.c * hu - hA
    have hnxny : l.nx ≠ 0 ∨ l.ny ≠ 0 := by
      by_contra hc; push_neg at hc; rw [hc.1, hc.2] at hu; norm_num at hu
    rcases hnxny with hnx | hny
    · have : l.nx * ((B.1 - A.1) * (l.c * l.ny + l.nx - A.2) - (B.2 - A.2) * (l.c * l.nx - l.ny - A.1)) = 0 := by
        linear_combination (l.c * l.ny + l.nx - A.2) * h1 - (B.2 - A.2) * h2
      exact (mul_eq_zero.mp this).resolve_left hnx
    · have : l.ny * ((B.1 - A.1) * (l.c * l.ny + l.nx - A.2) - (B.2 - A.2) * (l.c * l.nx - l.ny - A.1)) = 0 := by
        linear_combination (B.1 - A.1) * h2 - (l.c * l.nx - l.ny - A.1) * h1
      exact (mul_eq_zero.mp this).resolve_left hny
  have hon0 : onLineR2 (T.apply P0) (lineOfR2 (T.apply A) (T.apply B)) := by
    dsimp only [lineOfR2, onLineR2]
    rw [dif_neg hTA]
    dsimp only
    rw [evalLine_canonLineOf_eq_zero_iff hTA, T.vcross_apply, hcol0, mul_zero]
  have hon1 : onLineR2 (T.apply P1) (lineOfR2 (T.apply A) (T.apply B)) := by
    dsimp only [lineOfR2, onLineR2]
    rw [dif_neg hTA]
    dsimp only
    rw [evalLine_canonLineOf_eq_zero_iff hTA, T.vcross_apply, hcol1, mul_zero]
  exact (line_eq_of_onLine_R2 hon0 hon1 hTP).symm

lemma Similarity2D.applyLine_comp (T1 T2 : Similarity2D) (L : LineR2) :
    (T1.comp T2).applyLine L = T1.applyLine (T2.applyLine L) := by
  cases L with
  | none => rfl
  | some l =>
    set P0 : R2 := (l.c * l.nx, l.c * l.ny)
    set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
    have hP01 : P0 ≠ P1 := by
      intro heq
      have h1 : l.ny = 0 := by have := congrArg Prod.fst heq; dsimp [P0, P1] at this; linarith
      have h2 : l.nx = 0 := by have := congrArg Prod.snd heq; dsimp [P0, P1] at this; linarith
      have hu := l.unit; rw [h1, h2] at hu; norm_num at hu
    have hTP : T2.apply P0 ≠ T2.apply P1 := fun heq => hP01 (T2.apply_injective heq)
    have hL2 : T2.applyLine (some l) = some (canonLineOf (T2.apply P0) (T2.apply P1) hTP) := by
      dsimp only [Similarity2D.applyLine, lineOfR2]; rw [dif_neg hTP]
    rw [hL2]
    rw [T1.applyLine_eq_of_onLine (evalLine_canonLineOf_left hTP) (evalLine_canonLineOf_right hTP) hTP]
    dsimp only [Similarity2D.applyLine]
    rw [T1.apply_comp T2 P0, T1.apply_comp T2 P1]

lemma Similarity2D.applyCircle_comp (T1 T2 : Similarity2D) (W : CircleR2) :
    (T1.comp T2).applyCircle W = T1.applyCircle (T2.applyCircle W) := by
  unfold Similarity2D.applyCircle
  ext1
  · exact T1.apply_comp T2 W.center
  · simp [Similarity2D.comp, mul_assoc]

-- ── 6. Metric & predicate definitions on `ℝ × ℝ` ─────────────────────────────

noncomputable def angMeasureR2 (A B C : R2) : ℝ :=
  if A = B ∨ B = C then -1
  else Real.arccos (vdot (vsub A B) (vsub C B) / (distR2 A B * distR2 C B)) * (180 / Real.pi)

noncomputable def dangMeasureR2 (A V C : R2) : ℝ :=
  if A = V ∨ C = V then 0
  else if 0 ≤ vcross (vsub A V) (vsub C V) then angMeasureR2 A V C
  else 360 - angMeasureR2 A V C

noncomputable def arcMeasureR2 (W : CircleR2) (P Q : R2) : ℝ :=
  dangMeasureR2 P W.center Q

noncomputable def triAreaR2 (A B C : R2) : ℝ :=
  |vcross (vsub B A) (vsub C A)| / 2

noncomputable def quadAreaR2 (A B C D : R2) : ℝ :=
  |vcross (vsub B A) (vsub C A) + vcross (vsub C A) (vsub D A)| / 2

noncomputable def ptLineDistR2 (P : R2) : LineR2 → ℝ
  | none => 0
  | some l => |evalLine l P|

noncomputable def dlenR2 (A B C D : R2) : ℝ :=
  if C = D then 0 else vdot (vsub B A) (vsub D C) / distR2 C D

noncomputable def segRatioR2 (A B C D : R2) : ℝ :=
  if C = D then 0 else vdot (vsub B A) (vsub D C) / normSq (vsub D C)

noncomputable def circleAreaR2 (W : CircleR2) : ℝ := Real.pi * W.radius ^ 2
noncomputable def circumferenceR2 (W : CircleR2) : ℝ := 2 * Real.pi * W.radius

def collR2 (A B C : R2) : Prop := vcross (vsub B A) (vsub C A) = 0
def ncollR2 (A B C : R2) : Prop := ¬ collR2 A B C
def ccwR2 (A B C : R2) : Prop := 0 < vcross (vsub B A) (vsub C A)

def betweenR2 (A B C : R2) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ B = (A.1 + t * (C.1 - A.1), A.2 + t * (C.2 - A.2)) ∧ A ≠ C

def outR2 (A B C : R2) : Prop :=
  A ≠ B ∧ A ≠ C ∧ ∃ t : ℝ, 0 < t ∧ vsub C A = vsmul t (vsub B A)

def paraR2 : LineR2 → LineR2 → Prop
  | some l1, some l2 => l1.nx = l2.nx ∧ l1.ny = l2.ny
  | _, _ => False

def paraStrictR2 : LineR2 → LineR2 → Prop
  | some l1, some l2 => l1.nx = l2.nx ∧ l1.ny = l2.ny ∧ l1.c ≠ l2.c
  | _, _ => False

def perpR2 : LineR2 → LineR2 → Prop
  | some l1, some l2 => l1.nx * l2.nx + l1.ny * l2.ny = 0
  | _, _ => False

def sameSideR2 (A B : R2) : LineR2 → Prop
  | none => False
  | some l => 0 < evalLine l A * evalLine l B

def sameSideInclusiveR2 (A B : R2) : LineR2 → Prop
  | none => True
  | some l => 0 ≤ evalLine l A * evalLine l B

noncomputable def osR2 (A B C D : R2) : Prop := sameSideR2 C D (lineOfR2 A B)
noncomputable def tsR2 (A B C D : R2) : Prop := ¬ sameSideInclusiveR2 C D (lineOfR2 A B)

noncomputable def interiorR2 (X A B C : R2) : Prop :=
  sameSideR2 X C (lineOfR2 A B) ∧ sameSideR2 X A (lineOfR2 B C)

noncomputable def exteriorR2 (X A B C : R2) : Prop :=
  ncollR2 A B C ∧ ¬ interiorR2 X A B C ∧ ¬ onRayR2 X (rayOfR2 B A) ∧ ¬ onRayR2 X (rayOfR2 B C)

noncomputable def exteriorInclusiveR2 (X A B C : R2) : Prop :=
  ncollR2 A B C ∧ ¬ interiorR2 X A B C

def midpR2 (M A B : R2) : Prop := M = midpt A B

def reflectionR2 (A B : R2) : LineR2 → Prop
  | none => False
  | some l => B = (A.1 - 2 * evalLine l A * l.nx, A.2 - 2 * evalLine l A * l.ny)

noncomputable def isPerpBisectorR2 (L : LineR2) (A B : R2) : Prop :=
  A ≠ B ∧ onLineR2 (midpt A B) L ∧ perpR2 L (lineOfR2 A B)

/-- Tip `B + u_BA + u_BC` along the internal angle bisector of `∠ABC`. -/
noncomputable def bisectorTip (A B C : R2) : R2 :=
  let rA := distR2 A B
  let rC := distR2 C B
  (B.1 + (A.1 - B.1) / rA + (C.1 - B.1) / rC,
   B.2 + (A.2 - B.2) / rA + (C.2 - B.2) / rC)

lemma bisectorTip_comm (A B C : R2) : bisectorTip A B C = bisectorTip C B A := by
  unfold bisectorTip; ext <;> ring

noncomputable def isAngleBisectorR2 (L : LineR2) (A B C : R2) : Prop :=
  ncollR2 A B C ∧ L = lineOfR2 B (bisectorTip A B C)

noncomputable def isAngleBisectorRayR2 (R : RayR2) (A B C : R2) : Prop :=
  ncollR2 A B C ∧ R = rayOfR2 B (bisectorTip A B C)

noncomputable def tangentR2 (L : LineR2) (W : CircleR2) (T : R2) : Prop :=
  onCircleR2 T W ∧ onLineR2 T L ∧ perpR2 L (lineOfR2 W.center T)

-- Transversal angle-pair predicates (symmetric over both arms of each vertex)
noncomputable def altIntBase (A B C D E F : R2) (L : LineR2) : Prop :=
  L = lineOfR2 B E ∧ ncollR2 A B E ∧ ncollR2 D B E ∧
  collR2 B E C ∧ collR2 B E F ∧
  ¬ sameSideR2 A D L ∧ ¬ betweenR2 C B E ∧ B ≠ C ∧ ¬ betweenR2 F E B ∧ E ≠ F

noncomputable def alternateInteriorR2 (A B C D E F : R2) (L : LineR2) : Prop :=
  altIntBase A B C D E F L ∨ altIntBase C B A D E F L ∨
  altIntBase A B C F E D L ∨ altIntBase C B A F E D L

noncomputable def corrBase (A B C D E F : R2) (L : LineR2) : Prop :=
  L = lineOfR2 B E ∧ ncollR2 A B E ∧ ncollR2 D B E ∧
  collR2 B E C ∧ collR2 B E F ∧
  sameSideR2 A D L ∧ B ≠ C ∧ E ≠ F ∧
  (betweenR2 C B E ∨ betweenR2 B E F) ∧ (¬ betweenR2 C B E ∨ ¬ betweenR2 B E F)

noncomputable def correspondingR2 (A B C D E F : R2) (L : LineR2) : Prop :=
  corrBase A B C D E F L ∨ corrBase C B A D E F L ∨
  corrBase A B C F E D L ∨ corrBase C B A F E D L

noncomputable def ssIntBase (A B C D E F : R2) (L : LineR2) : Prop :=
  L = lineOfR2 B E ∧ ncollR2 A B E ∧ ncollR2 D B E ∧
  collR2 B E C ∧ collR2 B E F ∧
  sameSideR2 A D L ∧ ¬ betweenR2 C B E ∧ B ≠ C ∧ ¬ betweenR2 F E B ∧ E ≠ F

noncomputable def sameSideInteriorR2 (A B C D E F : R2) (L : LineR2) : Prop :=
  ssIntBase A B C D E F L ∨ ssIntBase C B A D E F L ∨
  ssIntBase A B C F E D L ∨ ssIntBase C B A F E D L

def adjacentSupplementaryR2 (A1 B1 C1 A2 B2 C2 : R2) : Prop :=
  B1 = B2 ∧ ((C1 = A2 ∧ betweenR2 A1 B1 C2) ∨ (A1 = C2 ∧ betweenR2 C1 B1 A2))

-- Triangles & quadrilaterals
def congtriR2 (A B C D E F : R2) : Prop :=
  ncollR2 A B C ∧ ncollR2 D E F ∧
  distR2 A B = distR2 D E ∧ distR2 B C = distR2 E F ∧ distR2 A C = distR2 D F

def simtriR2 (A B C D E F : R2) : Prop :=
  ncollR2 A B C ∧ ncollR2 D E F ∧
  ∃ k : ℝ, 0 < k ∧ distR2 D E = k * distR2 A B ∧ distR2 E F = k * distR2 B C ∧ distR2 D F = k * distR2 A C

noncomputable def convexQuadR2 (A B C D : R2) : Prop :=
  ncollR2 A B C ∧ ncollR2 B C D ∧ ncollR2 C D A ∧ ncollR2 D A B ∧
  ¬ sameSideR2 B D (lineOfR2 A C) ∧ ¬ sameSideR2 A C (lineOfR2 B D)

def parallelogramR2 (A B C D : R2) : Prop :=
  ncollR2 A B C ∧ B.1 - A.1 = C.1 - D.1 ∧ B.2 - A.2 = C.2 - D.2

noncomputable def rectangleR2 (A B C D : R2) : Prop :=
  parallelogramR2 A B C D ∧ perpR2 (lineOfR2 A B) (lineOfR2 B C)

def rhombusR2 (A B C D : R2) : Prop :=
  parallelogramR2 A B C D ∧ distR2 A B = distR2 B C

noncomputable def squareR2 (A B C D : R2) : Prop :=
  rectangleR2 A B C D ∧ distR2 A B = distR2 B C

noncomputable def trapezoidR2 (A B C D : R2) : Prop :=
  convexQuadR2 A B C D ∧
  (paraStrictR2 (lineOfR2 A B) (lineOfR2 C D) ∨ paraStrictR2 (lineOfR2 B C) (lineOfR2 A D))

def cyclicOrderedR2 (A B C D : R2) : Prop :=
  ∃ W : CircleR2, onCircleR2 A W ∧ onCircleR2 B W ∧ onCircleR2 C W ∧ onCircleR2 D W ∧
    ((ccwR2 A B C ∧ ccwR2 A C D) ∨ (ccwR2 C B A ∧ ccwR2 D C A))

-- ── 7. `EuclidGeom (ℝ × ℝ)` Instance ─────────────────────────────────────────

noncomputable instance instEuclidGeomR2 : GeoLib.EuclidGeom R2 where
  Line := LineR2
  Ray := RayR2
  Circle := CircleR2
  Transform := Similarity2D

  lineOf := lineOfR2
  rayOf := rayOfR2
  rayToLine := rayToLineR2
  validLineP L := L.isSome

  segLen := distR2
  angMeasure := angMeasureR2
  dangMeasure := dangMeasureR2
  arcMeasure := arcMeasureR2
  triArea := triAreaR2
  quadArea := quadAreaR2
  ptLineDist := ptLineDistR2
  dlen := dlenR2
  segRatio := segRatioR2
  circleArea := circleAreaR2
  circumference := circumferenceR2

  betweenP := betweenR2
  ccwP := ccwR2
  collP := collR2
  outP := outR2
  onLineP := onLineR2
  onRayP := onRayR2
  onCircleP := onCircleR2
  inCircleP := inCircleR2
  outCircleP := outCircleR2
  isCentreP O W := O = W.center
  sameCircleP W1 W2 := W1 = W2
  congCircleP W1 W2 := W1.radius = W2.radius
  simCircleP _ _ := True
  paraP := paraR2
  paraStrictP := paraStrictR2
  perpP := perpR2
  sameSideP := sameSideR2
  sameSideInclusiveP := sameSideInclusiveR2
  osP := osR2
  tsP := tsR2
  tangentP := tangentR2
  interiorP := interiorR2
  exteriorP := exteriorR2
  exteriorInclusiveP := exteriorInclusiveR2
  cyclicOrderedP := cyclicOrderedR2
  midpP := midpR2
  congtriP := congtriR2
  simtriP := simtriR2
  isPerpBisectorP := isPerpBisectorR2
  isAngleBisectorP := isAngleBisectorR2
  isAngleBisectorRayP := isAngleBisectorRayR2
  reflectionP := reflectionR2
  alternateInteriorP := alternateInteriorR2
  correspondingP := correspondingR2
  sameSideInteriorP := sameSideInteriorR2
  adjacentSupplementaryP := adjacentSupplementaryR2
  simpleQuadP := convexQuadR2
  convexQuadP := convexQuadR2
  parallelogramP := parallelogramR2
  rectangleP := rectangleR2
  rhombusP := rhombusR2
  squareP := squareR2
  trapezoidP := trapezoidR2

  isometryP T := T.scale = 1
  orientationPreservingP T := T.refl = false
  orientationReversingP T := T.refl = true
  pointImageP Q T P := Q = T.apply P
  lineImageP L' T L := L' = T.applyLine L
  circleImageP W' T W := W' = T.applyCircle W
  reflectionTransformP T L := T.scale = 1 ∧ T.refl = true ∧ ∀ P, onLineR2 P L → T.apply P = P
  rotationAboutP T O := T.scale = 1 ∧ T.refl = false ∧ T.apply O = O
  translationTransformP T := T.scale = 1 ∧ T.rc = 1 ∧ T.rs = 0 ∧ T.refl = false
  radiusHomothetyP T O A B := T.rc = 1 ∧ T.rs = 0 ∧ T.refl = false ∧ T.apply O = O ∧ distR2 (T.apply A) O = distR2 B O
  compositionOfP U T1 T2 := U = T1.comp T2
  inverseOfP U T := U = T.inv

end GeoLib.Model.R2
