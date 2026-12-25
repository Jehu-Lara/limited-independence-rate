/- Paper 09. The combinatorial part of stage two and the algebra of the law. Core library only. -/
namespace Velocidad
abbrev Conj := Nat → Bool
def ins (i : Nat) (T : Conj) : Conj := fun j => if j = i then true else T j
def Sub (S T : Conj) : Prop := ∀ j, S j = true → T j = true

theorem ins_comm (i j : Nat) (T : Conj) : ins i (ins j T) = ins j (ins i T) := by
  funext k; simp only [ins]; split <;> split <;> rfl
theorem sub_refl (T : Conj) : Sub T T := fun _ h => h
theorem sub_ins (i : Nat) (T : Conj) : Sub T (ins i T) := by
  intro j h; simp only [ins]; split <;> simp_all
theorem ins_mono (i : Nat) {S T : Conj} (h : Sub S T) : Sub (ins i S) (ins i T) := by
  intro j hj; simp only [ins] at *; split
  · rfl
  · next hn => exact h j (by simpa [hn] using hj)

/-- Gain from adding i. -/
def gan (f : Conj → Rat) (i : Nat) (T : Conj) : Rat := f (ins i T) - f T

/-- f is increasing with decreasing gains: monotone and submodular. -/
structure Adm (f : Conj → Rat) : Prop where
  mono : ∀ S T, Sub S T → f S ≤ f T
  dec : ∀ i S T, Sub S T → gan f i T ≤ gan f i S

theorem gan_nonneg {f} (h : Adm f) (i T) : 0 ≤ gan f i T := by
  have := h.mono T (ins i T) (sub_ins i T); simp only [gan]; grind

def insL : List Nat → Conj → Conj
  | [], T => T
  | i :: l, T => insL l (ins i T)
def sumG (f : Conj → Rat) (T : Conj) : List Nat → Rat
  | [] => 0
  | i :: l => gan f i T + sumG f T l

theorem sumG_anti {f} (h : Adm f) (l : List Nat) {S T : Conj} (hs : Sub S T) :
    sumG f T l ≤ sumG f S l := by
  induction l with
  | nil => simp only [sumG]; grind
  | cons i l ih => have := h.dec i S T hs; simp only [sumG]; grind

/-- Adding a whole list gains at most the sum of the gains. -/
theorem lista {f} (h : Adm f) (l : List Nat) : ∀ T, f (insL l T) - f T ≤ sumG f T l := by
  induction l with
  | nil => intro T; simp [insL, sumG]; grind
  | cons i l ih =>
    intro T
    have a := ih (ins i T); have b := sumG_anti h l (sub_ins i T)
    simp only [insL, sumG, gan]; grind

/-- Expectation over independent inclusions. -/
def ind : List (Nat × Rat) → (Conj → Rat) → Conj → Rat
  | [], g, T => g T
  | (i, q) :: l, g, T => (1 - q) * ind l g T + q * ind l g (ins i T)
def Prob (l : List (Nat × Rat)) : Prop := ∀ x ∈ l, 0 ≤ x.2 ∧ x.2 ≤ 1

theorem mulmono {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem ind_mono (l : List (Nat × Rat)) (hl : Prob l) {g k : Conj → Rat}
    (h : ∀ T, g T ≤ k T) : ∀ T, ind l g T ≤ ind l k T := by
  induction l with
  | nil => intro T; exact h T
  | cons x l ih =>
    obtain ⟨i, q⟩ := x
    intro T
    have hq := hl (i, q) (by simp)
    have hl' : Prob l := fun y hy => hl y (by simp [hy])
    have a := mulmono (show 0 ≤ 1 - q by grind) (ih hl' T)
    have b := mulmono hq.1 (ih hl' (ins i T))
    simp only [ind]; grind

theorem ind_lin (l : List (Nat × Rat)) (a b : Rat) (g k : Conj → Rat) :
    ∀ T, ind l (fun S => a * g S + b * k S) T = a * ind l g T + b * ind l k T := by
  induction l with
  | nil => intro T; rfl
  | cons x l ih => obtain ⟨i, q⟩ := x; intro T; simp only [ind, ih]; grind
theorem ind_const (l : List (Nat × Rat)) (c : Rat) : ∀ T, ind l (fun _ => c) T = c := by
  induction l with
  | nil => intro T; rfl
  | cons x l ih => obtain ⟨i, q⟩ := x; intro T; simp only [ind, ih]; grind

/-- A function that decreases when elements are added does not increase under random inclusions. -/
theorem ind_anti (l : List (Nat × Rat)) (hl : Prob l) {g : Conj → Rat}
    (h : ∀ S T, Sub S T → g T ≤ g S) : ∀ T, ind l g T ≤ g T := by
  induction l with
  | nil => intro T; simp only [ind]; grind
  | cons x l ih =>
    obtain ⟨i, q⟩ := x
    intro T
    have hq := hl (i, q) (by simp)
    have hl' : Prob l := fun y hy => hl y (by simp [hy])
    have a := mulmono (show 0 ≤ 1 - q by grind) (ih hl' T)
    have b := mulmono hq.1 (ih hl' (ins i T))
    have c := mulmono hq.1 (h T (ins i T) (sub_ins i T))
    simp only [ind]; grind

/-- Weighted sum of final gains, over a list l of weights and a list m of inclusions. -/
def fin (f : Conj → Rat) (m : List (Nat × Rat)) (T : Conj) : List (Nat × Rat) → Rat
  | [] => 0
  | (i, q) :: l => q * ind m (gan f i) T + fin f m T l

theorem fin_cons (f : Conj → Rat) (i : Nat) (q : Rat) (m : List (Nat × Rat)) (T : Conj)
    (l : List (Nat × Rat)) :
    fin f ((i, q) :: m) T l = (1 - q) * fin f m T l + q * fin f m (ins i T) l := by
  induction l with
  | nil => simp only [fin]; grind
  | cons x l ih => obtain ⟨j, r⟩ := x; simp only [fin, ih, ind]; grind

/-- Large elements: the gain from independent inclusions is at least the weighted final gains. -/
theorem paso {f} (h : Adm f) (l : List (Nat × Rat)) (hl : Prob l) :
    ∀ T, fin f l T l ≤ ind l f T - f T := by
  induction l with
  | nil => intro T; simp [fin, ind]; grind
  | cons x l ih =>
    obtain ⟨i, q⟩ := x
    intro T
    have hq := hl (i, q) (by simp)
    have hl' : Prob l := fun y hy => hl y (by simp [hy])
    have a := mulmono (show 0 ≤ 1 - q by grind) (ih hl' T)
    have b := mulmono hq.1 (ih hl' (ins i T))
    have c := mulmono hq.1 (ind_anti ((i, q) :: l) hl (g := gan f i) (h.dec i) T)
    have e := fin_cons f i q l T l
    simp only [fin] at *
    rw [e]
    simp only [ind, gan] at *
    grind

/-! The reference law P: a list of (weight, set). -/
def marg (P : List (Rat × Conj)) (i : Nat) : Rat :=
  match P with
  | [] => 0
  | (t, S) :: P => (if S i = true then t else 0) + marg P i
def val (f : Conj → Rat) : List (Rat × Conj) → Rat
  | [] => 0
  | (t, S) :: P => t * f S + val f P
def tot : List (Rat × Conj) → Rat
  | [] => 0
  | (t, _) :: P => t + tot P
/-- Sum over the list N of p_i times the gain of i. -/
def sumP (f : Conj → Rat) (p : Nat → Rat) (T : Conj) : List Nat → Rat
  | [] => 0
  | i :: N => p i * gan f i T + sumP f p T N
def LeyEn (N : List Nat) (P : List (Rat × Conj)) : Prop :=
  ∀ x ∈ P, 0 ≤ x.1 ∧ ∀ i, x.2 i = true → i ∈ N

theorem insL_sub (l : List Nat) : ∀ T, Sub T (insL l T) := by
  induction l with
  | nil => intro T; exact sub_refl T
  | cons i l ih => intro T j hj; exact ih (ins i T) j (sub_ins i T j hj)
theorem insL_mem (l : List Nat) : ∀ T, ∀ i ∈ l, insL l T i = true := by
  induction l with
  | nil => intro T i hi; simp at hi
  | cons k l ih =>
    intro T i hi
    rcases List.mem_cons.1 hi with h | h
    · subst h; exact insL_sub l (ins i T) i (by simp [ins])
    · exact ih (ins k T) i h

theorem sumP_split (f : Conj → Rat) (t : Rat) (S : Conj) (P : List (Rat × Conj)) (T : Conj)
    (N : List Nat) :
    sumP f (marg ((t, S) :: P)) T N = t * sumG f T (N.filter S) + sumP f (marg P) T N := by
  induction N with
  | nil => simp only [sumP, sumG, List.filter]; grind
  | cons i N ih =>
    have m : marg ((t, S) :: P) i = (if S i = true then t else 0) + marg P i := rfl
    simp only [sumP, ih, List.filter]
    rw [m]
    cases h : S i <;> simp only [sumG] <;> grind

/-- Basic inequality: E_P f - f(T) <= sum of p_i times the gain of i at T. -/
theorem cubre {f} (h : Adm f) (N : List Nat) (T : Conj) (P : List (Rat × Conj))
    (hP : LeyEn N P) : val f P - tot P * f T ≤ sumP f (marg P) T N := by
  induction P with
  | nil =>
    have e : ∀ M : List Nat, sumP f (marg []) T M = 0 := by
      intro M; induction M with
      | nil => rfl
      | cons i M ih =>
        have m : marg [] i = 0 := rfl
        simp only [sumP, ih]; rw [m]; grind
    rw [e]; simp only [val, tot]; grind
  | cons x P ih =>
    obtain ⟨t, S⟩ := x
    have hx := hP (t, S) (by simp)
    have a := ih (fun y hy => hP y (by simp [hy]))
    have b := lista h (N.filter S) T
    have c := h.mono S (insL (N.filter S) T) (fun i hi =>
      insL_mem _ T i (List.mem_filter.2 ⟨hx.2 i hi, hi⟩))
    have d := mulmono hx.1 (show f S - f T ≤ sumG f T (N.filter S) by grind)
    rw [sumP_split]; simp only [val, tot]; grind

/-! A slot: at most one element, i with probability a_i. -/
def wt (g : Conj → Rat) (T : Conj) : List (Nat × Rat) → Rat
  | [] => 0
  | (i, a) :: l => a * g (ins i T) + wt g T l
def peso : List (Nat × Rat) → Rat
  | [] => 0
  | (_, a) :: l => a + peso l
def slot (l : List (Nat × Rat)) (g : Conj → Rat) (T : Conj) : Rat := (1 - peso l) * g T + wt g T l
def Ran (l : List (Nat × Rat)) : Prop := (∀ x ∈ l, 0 ≤ x.2) ∧ peso l ≤ 1

theorem wt_mono (l : List (Nat × Rat)) (hl : ∀ x ∈ l, 0 ≤ x.2) {g k : Conj → Rat}
    (h : ∀ T, g T ≤ k T) (T) : wt g T l ≤ wt k T l := by
  induction l with
  | nil => simp only [wt]; grind
  | cons x l ih =>
    obtain ⟨i, a⟩ := x
    have p := mulmono (hl (i, a) (by simp)) (h (ins i T))
    have q := ih (fun y hy => hl y (by simp [hy]))
    simp only [wt]; grind
theorem slot_mono {l} (hl : Ran l) {g k : Conj → Rat} (h : ∀ T, g T ≤ k T) (T) :
    slot l g T ≤ slot l k T := by
  have a := wt_mono l hl.1 h T
  have b := mulmono (show 0 ≤ 1 - peso l by have := hl.2; grind) (h T)
  simp only [slot]; grind
theorem wt_lin (l : List (Nat × Rat)) (a b : Rat) (g k : Conj → Rat) (T) :
    wt (fun S => a * g S + b * k S) T l = a * wt g T l + b * wt k T l := by
  induction l with
  | nil => simp only [wt]; grind
  | cons x l ih => obtain ⟨i, q⟩ := x; simp only [wt, ih]; grind
theorem slot_lin (l : List (Nat × Rat)) (a b : Rat) (g k : Conj → Rat) (T) :
    slot l (fun S => a * g S + b * k S) T = a * slot l g T + b * slot l k T := by
  simp only [slot, wt_lin]; grind
theorem wt_const (l : List (Nat × Rat)) (c : Rat) (T) : wt (fun _ => c) T l = peso l * c := by
  induction l with
  | nil => simp only [wt, peso]; grind
  | cons x l ih => obtain ⟨i, q⟩ := x; simp only [wt, ih, peso]; grind
theorem slot_const (l : List (Nat × Rat)) (c : Rat) (T) : slot l (fun _ => c) T = c := by
  simp only [slot, wt_const]; grind
theorem wt_anti (l : List (Nat × Rat)) (hl : ∀ x ∈ l, 0 ≤ x.2) {g : Conj → Rat}
    (h : ∀ S T, Sub S T → g T ≤ g S) (T) : wt g T l ≤ peso l * g T := by
  induction l with
  | nil => simp only [wt, peso]; grind
  | cons x l ih =>
    obtain ⟨i, a⟩ := x
    have p := mulmono (hl (i, a) (by simp)) (h T (ins i T) (sub_ins i T))
    have q := ih (fun y hy => hl y (by simp [hy]))
    simp only [wt, peso]; grind

def lista_h (h : Rat) (p : Nat → Rat) (N : List Nat) : List (Nat × Rat) := N.map fun i => (i, h * p i)

theorem slot_gana (f : Conj → Rat) (h : Rat) (p : Nat → Rat) (T) (N : List Nat) :
    slot (lista_h h p N) f T - f T = h * sumP f p T N := by
  induction N with
  | nil => simp only [lista_h, List.map, slot, wt, peso, sumP]; grind
  | cons i N ih =>
    simp only [lista_h, List.map, slot, wt, peso, sumP, gan] at *; grind
theorem fin_suma (f : Conj → Rat) (h : Rat) (p : Nat → Rat) (m : List (Nat × Rat)) (T)
    (N : List Nat) : fin f m T (lista_h h p N) = h * ind m (fun S => sumP f p S N) T := by
  induction N with
  | nil => simp only [lista_h, List.map, fin, sumP, ind_const]; grind
  | cons i N ih =>
    have e := ind_lin m (p i) 1 (gan f i) (fun S => sumP f p S N) T
    have e2 : (fun S => sumP f p S (i :: N)) =
        fun S => p i * gan f i S + 1 * sumP f p S N := by funext S; simp only [sumP]; grind
    simp only [lista_h, List.map, fin] at *
    rw [e2, e, ih]; grind

/-- One step: a slot for the small elements, then the large ones, independently. -/
def Step (h : Rat) (p : Nat → Rat) (C G : List Nat) (g : Conj → Rat) (T : Conj) : Rat :=
  slot (lista_h h p C) (fun S => ind (lista_h h p G) g S) T
def pow (h : Rat) (p : Nat → Rat) (C G : List Nat) : Nat → (Conj → Rat) → Conj → Rat
  | 0, g => g
  | k + 1, g => pow h p C G k (Step h p C G g)

section
variable {f : Conj → Rat} (hf : Adm f) (h : Rat) (p : Nat → Rat) (C G : List Nat)
  (hC : Ran (lista_h h p C)) (hG : Prob (lista_h h p G))
include hC hG
theorem Step_mono {g k : Conj → Rat} (hh : ∀ T, g T ≤ k T) (T) :
    Step h p C G g T ≤ Step h p C G k T :=
  slot_mono hC (fun S => ind_mono _ hG hh S) T
omit hC hG in
theorem Step_lin (a b : Rat) (g k : Conj → Rat) (T) :
    Step h p C G (fun S => a * g S + b * k S) T = a * Step h p C G g T + b * Step h p C G k T := by
  simp only [Step, ind_lin, slot_lin]
omit hC hG in
theorem Step_const (c : Rat) (T) : Step h p C G (fun _ => c) T = c := by
  simp only [Step, ind_const, slot_const]
theorem Step_anti {g : Conj → Rat} (hh : ∀ S T, Sub S T → g T ≤ g S) (T) :
    Step h p C G g T ≤ g T := by
  have a := slot_mono hC (fun S => ind_anti _ hG hh S) T
  have b := wt_anti _ hC.1 hh T
  simp only [Step, slot] at *; grind
theorem pow_mono (n : Nat) : ∀ {g k : Conj → Rat}, (∀ T, g T ≤ k T) → ∀ T,
    pow h p C G n g T ≤ pow h p C G n k T := by
  induction n with
  | zero => intro g k hh T; exact hh T
  | succ n ih => intro g k hh T; exact ih (Step_mono h p C G hC hG hh) T
omit hC hG in
theorem pow_lin (n : Nat) (a b : Rat) : ∀ (g k : Conj → Rat) (T),
    pow h p C G n (fun S => a * g S + b * k S) T = a * pow h p C G n g T + b * pow h p C G n k T := by
  induction n with
  | zero => intro g k T; rfl
  | succ n ih =>
    intro g k T
    have e : Step h p C G (fun S => a * g S + b * k S) =
        fun S => a * Step h p C G g S + b * Step h p C G k S := by
      funext S; exact Step_lin h p C G a b g k S
    simp only [pow, e, ih]
omit hC hG in
theorem pow_const (n : Nat) (c : Rat) (T) : pow h p C G n (fun _ => c) T = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : Step h p C G (fun _ => c) = fun _ => c := by funext S; exact Step_const h p C G c S
    simp only [pow, e, ih]

include hf
theorem Step_gana (T) : f T + h * sumP f p T C + h * Step h p C G (fun S => sumP f p S G) T
    ≤ Step h p C G f T := by
  have a := slot_gana f h p T C
  have b := slot_mono hC (g := fun S => 1 * f S + h * ind (lista_h h p G) (fun S => sumP f p S G) S)
    (k := fun S => ind (lista_h h p G) f S) (fun S => by
      have := paso hf _ hG S; rw [fin_suma] at this; grind) T
  rw [slot_lin] at b
  simp only [Step]; grind

theorem sumP_anti (hp : ∀ i, 0 ≤ p i) (N : List Nat) (S T : Conj) (hs : Sub S T) :
    sumP f p T N ≤ sumP f p S N := by
  clear hC hG
  induction N with
  | nil => simp only [sumP]; grind
  | cons i N ih => have := mulmono (hp i) (hf.dec i S T hs); simp only [sumP]; grind
theorem sumP_nonneg (hp : ∀ i, 0 ≤ p i) (N : List Nat) (T : Conj) : 0 ≤ sumP f p T N := by
  clear hC hG
  induction N with
  | nil => simp only [sumP]; grind
  | cons i N ih => have := mulmono (hp i) (gan_nonneg hf i T); simp only [sumP]; grind
end

/-- Stage two. P is any law on C ++ G with total weight 1, and V = E_P f. After K steps, V - E f <= (1-h)^K (V - f T) + h * (weighted gain of the large elements at T). -/
theorem etapa {f} (hf : Adm f) (h : Rat) (h0 : 0 ≤ h) (h1 : h ≤ 1) (C G : List Nat)
    (P : List (Rat × Conj)) (hP : LeyEn (C ++ G) P) (hT : tot P = 1)
    (hC : Ran (lista_h h (marg P) C)) (hG : Prob (lista_h h (marg P) G)) (T : Conj) (K : Nat) :
    val f P - pow h (marg P) C G K f T ≤
      (1 - h) ^ K * (val f P - f T) + h * sumP f (marg P) T G := by
  have hp : ∀ i, 0 ≤ marg P i := by
    clear hC hG hT
    induction P with
    | nil => intro i; simp only [marg]; grind
    | cons x P ih =>
      intro i; obtain ⟨t, S⟩ := x
      have a := (hP (t, S) (by simp)).1; have b := ih (fun y hy => hP y (by simp [hy])) i
      simp only [marg]; split <;> grind
  let B : Conj → Rat := fun S => sumP f (marg P) S G
  have hB : ∀ S T, Sub S T → B T ≤ B S := fun S T hs => sumP_anti hf h _ C G hC hG hp G S T hs
  have hB0 : ∀ T, 0 ≤ B T := fun T => sumP_nonneg hf h _ C G hC hG hp G T
  have ap : ∀ (M : List Nat) S, sumP f (marg P) S (M ++ G) = sumP f (marg P) S M + B S := by
    intro M S; induction M with
    | nil => simp only [List.nil_append, sumP, B]; grind
    | cons i M ih => simp only [List.cons_append, sumP, ih]; grind
  have uno : ∀ S, h * val f P + ((1 - h) * f S + h * (Step h (marg P) C G B S - B S)) ≤
      Step h (marg P) C G f S := by
    intro S
    have a := Step_gana hf h (marg P) C G hC hG S
    have b := cubre hf (C ++ G) S P hP
    rw [ap, hT] at b
    have c := mulmono h0 b
    grind
  have rec1 : ∀ n, h * val f P + (1 - h) * pow h (marg P) C G n f T +
      h * (pow h (marg P) C G (n+1) B T - pow h (marg P) C G n B T) ≤
      pow h (marg P) C G (n+1) f T := by
    intro n
    have a := pow_mono h (marg P) C G hC hG n uno T
    have e1 : (fun S => h * val f P + ((1 - h) * f S + h * (Step h (marg P) C G B S - B S))) =
        fun S => 1 * (h * val f P) + 1 * ((1 - h) * f S +
          h * (1 * Step h (marg P) C G B S + (-1) * B S)) := by funext S; grind
    rw [e1, pow_lin, pow_const, pow_lin, pow_lin] at a
    simp only [pow]; grind
  have bpos : ∀ n, 0 ≤ pow h (marg P) C G n B T := by
    intro n
    have a := pow_mono h (marg P) C G hC hG n hB0 T
    rw [pow_const] at a; exact a
  have bdec : ∀ n, pow h (marg P) C G (n+1) B T ≤ pow h (marg P) C G n B T := by
    intro n
    exact pow_mono h (marg P) C G hC hG n (Step_anti h (marg P) C G hC hG hB) T
  have b0 : ∀ n, pow h (marg P) C G n B T ≤ B T := by
    intro n; induction n with
    | zero => simp only [pow]; grind
    | succ n ih => have := bdec n; grind
  have fuerte : ∀ n, val f P - pow h (marg P) C G n f T ≤
      (1 - h) ^ n * (val f P - f T) + h * (B T - pow h (marg P) C G n B T) := by
    intro n; induction n with
    | zero => simp only [pow, Rat.pow_zero]; grind
    | succ n ih =>
      have a := rec1 n
      have b := mulmono (show 0 ≤ 1 - h by grind) ih
      have c := mulmono h0 (mulmono h0 (show 0 ≤ B T - pow h (marg P) C G n B T by
        have := b0 n; grind))
      rw [Rat.pow_succ]; grind
  have a := fuerte K
  have b := mulmono h0 (bpos K)
  simp only [B] at *; grind

/-! Algebra of the law. -/
/-- Two elements missed by one slot. -/
theorem par (a b : Rat) (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0) :
    1 - a - b = (1 - a) * (1 - b) * (1 - (a / (1 - a)) * (b / (1 - b))) := by grind
/-- The marginal of a small element fits (multiplied by 1 - h p). -/
theorem cabe (p h : Rat) (hh : 2 * h ≤ 1) :
    (1 - p) * (1 - h * p) ≤ (1 - p / 2) * (1 - h * p - p / 2) := by
  have a : 0 ≤ p * p := by
    rcases Rat.le_total (a := 0) (b := p) with h | h
    · have := mulmono h h; grind
    · have := mulmono (show 0 ≤ -p by grind) (show 0 ≤ -p by grind); grind
  have b := mulmono a (show 0 ≤ 1 - 2 * h by grind)
  grind
/-- Exact cancellation of the covariance. x = K a_i a_j. -/
theorem compensa (h e x : Rat) (h1 : h * e ≠ 0) (h2 : 2 - h * e ≠ 0) :
    (1 - h*e/(2 - h*e)) * (1 - x) + h*e/(2 - h*e) * (1 + 2*(1 - h*e)/(h*e) * x) = 1 := by grind
/-- The square that determines kappa, with c = e - 2. -/
theorem cuadrado (c y : Rat) (h1 : c ≠ 0) (h2 : c + 1 ≠ 0) :
    (c+2) * (1 - y) = 2 - y - (c+1)*(c+1)/(4*c) * (y*y) +
      (c+1)*(c+1)/(4*c) * ((y - 2*c/(c+1)) * (y - 2*c/(c+1))) := by grind
/-- Falling factorial and differences of U(N) = [g]_N/[n]_N with r = n - g. -/
def cae (a : Rat) : Nat → Rat
  | 0 => 1
  | j + 1 => cae a j * (a - j)
theorem diferencia (g n : Rat) (j N : Nat) (h : cae n (N + j) ≠ 0) (h' : n - (N + j : Nat) ≠ 0) :
    cae (n - g) j * cae g N / cae n (N + j) - cae (n - g) j * cae g (N+1) / cae n (N + j + 1)
      = cae (n - g) (j+1) * cae g N / cae n (N + j + 1) := by
  simp only [cae]
  have e : ((N + j : Nat) : Rat) = (N : Rat) + (j : Rat) := by exact_mod_cast Rat.natCast_add N j
  rw [e] at *
  grind
end Velocidad
#print axioms Velocidad.etapa
#print axioms Velocidad.par
#print axioms Velocidad.cabe
#print axioms Velocidad.compensa
#print axioms Velocidad.cuadrado
#print axioms Velocidad.diferencia
