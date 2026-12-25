/- Paper 09, section on arbitrary marginals. Algebraic part. Core library only. Not included: existence of the law, the Charlier expansion, repetitions, the comparison with copies, and limits. -/
namespace Copias
abbrev M := Nat → Nat → Rat
def sg (g : M) : M := fun i j => g i j - g (i+1) j - g i (j+1)
def D1 (g : M) : M := fun i j => g (i+1) j - g i j
def E (g : M) : M := fun i j => g i (j+1)
def it (F : M → M) : Nat → M → M
  | 0, g => g
  | n+1, g => F (it F n g)
def neg (g : M) : M := fun i j => -(g i j)
def add (g k : M) : M := fun i j => g i j + k i j
/-- Remainder: R(0) = 0, R(m+1) = Delta_1^m sigma - E R(m). -/
def R (g : M) : Nat → M
  | 0 => fun _ _ => 0
  | m+1 => fun i j => it D1 m (sg g) i j - E (R g m) i j

theorem conm (m : Nat) (g : M) : it D1 m (E g) = E (it D1 m g) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [it, ih]; rfl
theorem corre (F : M → M) (m : Nat) (g : M) : it F m (F g) = it F (m+1) g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [it] at *; rw [ih]
theorem lineal (m : Nat) (g k : M) : ∀ i j,
    it D1 m (fun a b => -(g a b) - k a b) i j = -(it D1 m g i j) - it D1 m k i j := by
  induction m with
  | zero => intro i j; rfl
  | succ m ih => intro i j; simp only [it, D1, ih]; grind
theorem D1_eq (g : M) : D1 g = fun a b => -(E g a b) - sg g a b := by
  funext i j; simp only [D1, E, sg]; grind

/-- Identity (iter): Delta_1^m g = (-E)^m g - R(m). -/
theorem identidad (g : M) (m : Nat) : ∀ i j,
    it D1 m g i j = it (fun k => neg (E k)) m g i j - R g m i j := by
  induction m with
  | zero => intro i j; simp only [it, R]; grind
  | succ m ih =>
    intro i j
    have a : it D1 (m+1) g i j = -(E (it D1 m g) i j) - it D1 m (sg g) i j := by
      rw [← corre, D1_eq g, lineal, conm]
    have b := ih i (j+1)
    rw [a]; simp only [it, R, neg, E] at *; rw [b]; grind

/-- Lower bounds for g used in Step 4. -/
theorem fila_alta (g : M) (i j) (h : g i (j+1) ≤ g i j) : -(sg g i j) ≤ g (i+1) j := by
  simp only [sg]; grind
theorem fila_cero (g : M) (d : Rat) (h0 : g 0 0 = 1) (h : g 0 0 - g 0 1 ≤ d)
    (c : ∀ j, g 0 (j+1) - g 0 (j+2) ≤ g 0 j - g 0 (j+1)) :
    ∀ j : Nat, 1 - (j : Rat) * d ≤ g 0 j := by
  have s : ∀ j, g 0 j - g 0 (j+1) ≤ d := by
    intro j; induction j with
    | zero => exact h
    | succ j ih => exact Rat.le_trans (c j) ih
  intro j; induction j with
  | zero => rw [h0]; simp; grind
  | succ j ih => have := s j; rw [show ((j+1 : Nat) : Rat) = (j : Rat) + 1 by simp]; grind

/-- sigma >= 0, set by set: T, C = S∩C, H = S∩H with S = C ∪ H. -/
theorem holgura {α : Type} (f : (α → Bool) → Rat)
    (mono : ∀ S T : α → Bool, (∀ x, S x = true → T x = true) → f S ≤ f T)
    (sub : ∀ S T : α → Bool, f (fun x => S x || T x) + f (fun x => S x && T x) ≤ f S + f T)
    (T C H : α → Bool) (dis : ∀ x, (C x && H x) = (C x && H x)) :
    f (fun x => C x || H x) + f T ≤ f (fun x => T x || C x) + f (fun x => T x || H x) := by
  have a := sub (fun x => T x || C x) (fun x => T x || H x)
  have e : (fun x => (T x || C x) && (T x || H x)) = T := by
    funext x; have := dis x; revert this; cases T x <;> cases C x <;> cases H x <;> simp
  have b := mono (fun x => C x || H x) (fun x => (T x || C x) || (T x || H x)) (by
    intro x; show (C x || H x) = true → ((T x || C x) || (T x || H x)) = true
    cases T x <;> cases C x <;> cases H x <;> simp)
  simp only [e] at a; grind

/-- Positivity: if Pi+ + Pi- <= 2 (Pi+ - Pi-), a density between 1/2 and 3/2 gives no negative mass. -/
theorem positiva {p q x y : Rat} (h : p + q ≤ 2 * (p - q)) (hx : p * (1/2) ≤ x)
    (hy : y ≤ q * (3/2)) : 0 ≤ x - y := by grind
#print axioms identidad
#print axioms fila_cero
#print axioms holgura
end Copias
