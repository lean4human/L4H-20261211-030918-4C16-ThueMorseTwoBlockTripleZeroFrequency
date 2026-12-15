import Target

open Filter Finset
open scoped BigOperators Topology

def fixedWord : ℕ → Bool
  | 0 => false
  | 1 => false
  | n + 2 =>
    if (n + 2) % 3 = 0 then fixedWord (2 * ((n + 2) / 3))
    else if (n + 2) % 3 = 1 then fixedWord (2 * ((n + 2) / 3) + 1)
    else !(fixedWord (2 * ((n + 2) / 3) + 1))
termination_by n => n
decreasing_by all_goals omega

theorem fixedWord_large (i : ℕ) (hi : 2 ≤ i) :
    fixedWord i = (if i % 3 = 0 then fixedWord (2 * (i / 3))
      else if i % 3 = 1 then fixedWord (2 * (i / 3) + 1)
      else !(fixedWord (2 * (i / 3) + 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [fixedWord]

theorem fixedWord_recurrence (n : ℕ) :
    fixedWord (3 * n) = fixedWord (2 * n) ∧
    fixedWord (3 * n + 1) = fixedWord (2 * n + 1) ∧
    fixedWord (3 * n + 2) = !(fixedWord (2 * n + 1)) := by
  rcases n with _ | n
  · norm_num [fixedWord]
  · constructor
    · rw [fixedWord_large _ (by omega)]
      have hm : (3 * (n + 1)) % 3 = 0 := by omega
      have hq : (3 * (n + 1)) / 3 = n + 1 := by omega
      simp [hm, hq]
    · constructor
      · rw [fixedWord_large _ (by omega)]
        have hm : (3 * (n + 1) + 1) % 3 = 1 := by omega
        have hq : (3 * (n + 1) + 1) / 3 = n + 1 := by omega
        simp [hm, hq]
      · rw [fixedWord_large _ (by omega)]
        have hm : (3 * (n + 1) + 2) % 3 = 2 := by omega
        have hq : (3 * (n + 1) + 2) / 3 = n + 1 := by omega
        simp [hm, hq]

-- Rewrite the signed symbol after one substitution.
def sourceIndex (i : ℕ) : ℕ := 2 * (i / 3) + if i % 3 = 0 then 0 else 1

def sourceSign (i : ℕ) : ℤ := if i % 3 = 2 then -1 else 1

def literal : ℕ → ℕ → ℕ × ℤ
  | 0, i => (i, 1)
  | h + 1, i =>
    let previous := literal h (sourceIndex i)
    (previous.1, sourceSign i * previous.2)

-- Each signed symbol squares to one, so equal indices cancel in a monomial.
def toggle (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: js => if i = j then js else if i < j then i :: j :: js else j :: toggle i js

abbrev Coefficients := List (List ℕ × ℤ)

def terms (literals : List (ℕ × ℤ)) : Coefficients :=
  literals.foldr
    (fun (i,c) rest => rest ++ rest.map (fun (key,d) => (toggle i key,c*d)))
    [([],1)]

def addTerm (key : List ℕ) (c : ℤ) : Coefficients → Coefficients
  | [] => [(key,c)]
  | (key',d) :: rest =>
    if key = key' then
      if c + d = 0 then rest else (key,c+d) :: rest
    else (key',d) :: addTerm key c rest

def addCoefficients (left right : Coefficients) : Coefficients :=
  right.foldl (fun acc (key,c) => addTerm key c acc) left

def positionCoeffs (depth i : ℕ) : Coefficients :=
  terms [literal depth i, literal depth (i+1), literal depth (i+2)]

def blockCoeffs (depth : ℕ) : ℕ → ℕ → Coefficients
  | 0, first => positionCoeffs depth first
  | k+1, first =>
    addCoefficients
      (addCoefficients (blockCoeffs depth k first)
        (blockCoeffs depth k (first + 3^k)))
      (blockCoeffs depth k (first + 2 * 3^k))

def upperTerm (entry : List ℕ × ℤ) : ℤ :=
  if entry.1.isEmpty then entry.2 else |entry.2|

def signInt (i : ℕ) : ℤ := if fixedWord i then -1 else 1

theorem signInt_sq (i : ℕ) : signInt i * signInt i = 1 := by
  unfold signInt
  split <;> norm_num

theorem signInt_abs (i : ℕ) : |signInt i| = 1 := by
  unfold signInt
  split <;> norm_num

theorem signInt_recurrence (n : ℕ) :
    signInt (3 * n) = signInt (2 * n) ∧
    signInt (3 * n + 1) = signInt (2 * n + 1) ∧
    signInt (3 * n + 2) = -signInt (2 * n + 1) := by
  obtain ⟨h0,h1,h2⟩ := fixedWord_recurrence n
  unfold signInt
  rw [h0,h1,h2]
  cases fixedWord (2 * n + 1) <;> norm_num

theorem signInt_step (q i : ℕ) :
    signInt (3*q+i) = sourceSign i * signInt (2*q+sourceIndex i) := by
  obtain ⟨h0,h1,h2⟩ := signInt_recurrence (q+i/3)
  unfold sourceSign sourceIndex
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hi with hi | hi | hi
  · norm_num [hi]
    rw [show 3*q+i = 3*(q+i/3) by omega,
      show 2*q+2*(i/3) = 2*(q+i/3) by omega]
    exact h0
  · norm_num [hi]
    rw [show 3*q+i = 3*(q+i/3)+1 by omega,
      show 2*q+(2*(i/3)+1) = 2*(q+i/3)+1 by omega]
    exact h1
  · norm_num [hi]
    rw [show 3*q+i = 3*(q+i/3)+2 by omega,
      show 2*q+(2*(i/3)+1) = 2*(q+i/3)+1 by omega]
    exact h2

theorem literal_sound (depth q i : ℕ) :
    signInt (3^depth*q+i) = (literal depth i).2 * signInt (2^depth*q+(literal depth i).1) := by
  induction depth generalizing q i with
  | zero => simp [literal]
  | succ h ih =>
    rw [show 3^(h+1)*q = 3*(3^h*q) by rw [pow_succ']; ac_rfl,
      signInt_step,
      show 2*(3^h*q) = 3^h*(2*q) by ring,
      ih (2*q), literal, mul_assoc]
    congr 2
    rw [pow_succ']
    ring

def evalKey (a : ℕ → ℤ) (key : List ℕ) : ℤ := (key.map a).prod

def evalCoefficients (a : ℕ → ℤ) (p : Coefficients) : ℤ :=
  (p.map (fun (key,c) => c * evalKey a key)).sum

theorem toggle_sound {a : ℕ → ℤ} (hs : ∀ i, a i * a i = 1) (i : ℕ) (key : List ℕ) :
    evalKey a (toggle i key) = a i * evalKey a key := by
  induction key with
  | nil => simp [toggle, evalKey]
  | cons j js ih =>
    unfold toggle
    split_ifs with he hl
    · subst j
      simp only [evalKey, List.map_cons, List.prod_cons]
      rw [←mul_assoc, hs, one_mul]
    · simp [evalKey]
    · simp only [evalKey, List.map_cons, List.prod_cons] at *
      rw [ih]
      ring

theorem eval_addTerm (a : ℕ → ℤ) (key : List ℕ) (c : ℤ) (p : Coefficients) :
    evalCoefficients a (addTerm key c p) = c * evalKey a key + evalCoefficients a p := by
  induction p with
  | nil => simp [addTerm, evalCoefficients]
  | cons h rest ih =>
    obtain ⟨key',d⟩ := h
    unfold addTerm
    split_ifs with he hz
    · subst key'
      simp only [evalCoefficients, List.map_cons, List.sum_cons]
      linear_combination -(evalKey a key) * hz
    · subst key'
      simp only [evalCoefficients, List.map_cons, List.sum_cons]
      ring
    · simp only [evalCoefficients, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem eval_merge_fold (a : ℕ → ℤ) (left right : Coefficients) :
    evalCoefficients a (addCoefficients left right) =
      evalCoefficients a left + evalCoefficients a right := by
  induction right generalizing left with
  | nil => simp [addCoefficients, evalCoefficients]
  | cons h tail ih =>
    obtain ⟨key,c⟩ := h
    change evalCoefficients a (addCoefficients (addTerm key c left) tail) = _
    rw [ih, eval_addTerm]
    simp only [evalCoefficients, List.map_cons, List.sum_cons]
    ring

theorem eval_expanded {a : ℕ → ℤ} (hs : ∀ i, a i * a i = 1) (i : ℕ) (c : ℤ)
    (p : Coefficients) :
    evalCoefficients a (p.map (fun (key,d) => (toggle i key,c*d))) =
      (c * a i) * evalCoefficients a p := by
  induction p with
  | nil => simp [evalCoefficients]
  | cons h tail ih =>
    obtain ⟨key,d⟩ := h
    simp only [evalCoefficients, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, toggle_sound hs]
    ring

theorem eval_terms {a : ℕ → ℤ} (hs : ∀ i, a i * a i = 1) (ls : List (ℕ × ℤ)) :
    evalCoefficients a (terms ls) =
      (ls.map (fun (i,c) => 1 + c * a i)).prod := by
  induction ls with
  | nil => simp [terms, evalCoefficients, evalKey]
  | cons h tail ih =>
    obtain ⟨i,c⟩ := h
    change evalCoefficients a ((terms tail) ++ (terms tail).map
      (fun (key,d) => (toggle i key,c*d))) = _
    rw [show ∀ (p q : Coefficients), evalCoefficients a (p ++ q) =
        evalCoefficients a p + evalCoefficients a q by
          intros; simp only [evalCoefficients, List.map_append, List.sum_append]]
    rw [eval_expanded hs, ih]
    simp only [List.map_cons, List.prod_cons]
    ring

-- A single aligned block has 729 starting positions.
theorem block_bound : ((blockCoeffs 6 6 0).map upperTerm).sum ≤ 456 := by decide +kernel

def tripleZero (i : ℕ) : Prop :=
  fixedWord i = false ∧ fixedWord (i+1) = false ∧ fixedWord (i+2) = false

instance (i : ℕ) : Decidable (tripleZero i) := by unfold tripleZero; infer_instance

theorem indicator_sign (i : ℕ) :
    (1 + signInt i) * (1 + signInt (i+1)) * (1 + signInt (i+2)) =
      if tripleZero i then 8 else 0 := by
  have identity (a b c : Bool) :
      (1 + (if a then -1 else 1) : ℤ) * (1 + (if b then -1 else 1)) *
        (1 + (if c then -1 else 1)) = (if a = false ∧ b = false ∧ c = false then 8 else 0) := by
    cases a <;> cases b <;> cases c <;> decide
  exact identity (fixedWord i) (fixedWord (i+1)) (fixedWord (i+2))

def translatedSigns (depth q : ℕ) (i : ℕ) : ℤ := signInt (2^depth*q+i)

theorem eval_position (depth q i : ℕ) :
    evalCoefficients (translatedSigns depth q) (positionCoeffs depth i) =
      if tripleZero (3^depth*q+i) then 8 else 0 := by
  unfold positionCoeffs
  rw [eval_terms (a := translatedSigns depth q) (fun j => signInt_sq _)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  unfold translatedSigns
  rw [← literal_sound, ← literal_sound, ← literal_sound]
  rw [show ∀ (b j : ℕ), b+(j+1) = b+j+1 by omega,
    show ∀ (b j : ℕ), b+(j+2) = b+j+2 by omega]
  rw [←mul_assoc, indicator_sign]

theorem eval_block (depth q height first : ℕ) :
    evalCoefficients (translatedSigns depth q) (blockCoeffs depth height first) =
      ∑ j ∈ range (3^height), if tripleZero (3^depth*q+first+j) then (8 : ℤ) else 0 := by
  induction height generalizing first with
  | zero =>
    simpa [blockCoeffs] using eval_position depth q first
  | succ k ih =>
    rw [blockCoeffs, eval_merge_fold, eval_merge_fold, ih, ih, ih]
    have hsplit : 3^(k+1) = 3^k + 3^k + 3^k := by rw [pow_succ]; omega
    rw [hsplit, sum_range_add, sum_range_add]
    simp only [show ∀ a b c : ℕ, a + (b+c) = a+b+c by omega,
      show ∀ n : ℕ, 2*n = n+n by omega]

theorem evalKey_abs {a : ℕ → ℤ} (ha : ∀ i, |a i| = 1) (key : List ℕ) :
    |evalKey a key| = 1 := by
  induction key with
  | nil => simp [evalKey]
  | cons i rest ih =>
    simp only [evalKey, List.map_cons, List.prod_cons] at ih ⊢
    rw [abs_mul, ha, ih, mul_one]

theorem eval_bounded {a : ℕ → ℤ} (ha : ∀ i, |a i| = 1) (p : Coefficients) :
    evalCoefficients a p ≤ (p.map upperTerm).sum := by
  induction p with
  | nil => simp [evalCoefficients]
  | cons h tail ih =>
    obtain ⟨key,c⟩ := h
    simp only [evalCoefficients, List.map_cons, List.sum_cons] at ih ⊢
    apply add_le_add _ ih
    cases key with
    | nil => simp [upperTerm,evalKey]
    | cons i rest =>
      simp only [upperTerm, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      calc
        c * evalKey a (i :: rest) ≤ |c * evalKey a (i :: rest)| := le_abs_self _
        _ = |c| := by rw [abs_mul, evalKey_abs ha, mul_one]

def countPrefix (length : ℕ) : ℤ :=
  ∑ i ∈ range length, if tripleZero i then 1 else 0

theorem countBlock (q : ℕ) :
    (∑ i ∈ range 729, if tripleZero (729*q+i) then (1 : ℤ) else 0) ≤ 57 := by
  have hb := (eval_bounded (a := translatedSigns 6 q) (fun i => signInt_abs _)
    (blockCoeffs 6 6 0)).trans block_bound
  rw [eval_block] at hb
  change (∑ i ∈ range 729, if tripleZero (729*q+i) then (8 : ℤ) else 0) ≤ 456 at hb
  have hEq : (∑ i ∈ range 729, if tripleZero (729*q+i) then (8 : ℤ) else 0) =
      8 * ∑ i ∈ range 729, if tripleZero (729*q+i) then (1 : ℤ) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : tripleZero (729*q+i) <;> simp [h]
  rw [hEq] at hb
  omega

theorem countPrefix_bound (q : ℕ) : countPrefix (729*q) ≤ 57*(q : ℤ) := by
  induction q with
  | zero => simp [countPrefix]
  | succ q ih =>
    unfold countPrefix at *
    rw [Nat.mul_succ, sum_range_add, Nat.cast_succ]
    have hb := countBlock q
    omega

theorem countPrefix_eq_card (length : ℕ) :
    countPrefix length = ((range length).filter tripleZero).card := by
  classical
  unfold countPrefix
  rw [← sum_filter]
  simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hh := h fixedWord (fixedWord.eq_1) (fixedWord.eq_2) fixedWord_recurrence
  let selected : ℕ → ℕ := fun q => 729*q+2
  have hselected : Tendsto selected atTop atTop :=
    tendsto_atTop_mono (fun q => (show q ≤ selected q by dsimp [selected]; omega)) tendsto_id
  have hl := hh.comp hselected
  have hle : (1 / 12 : ℝ) ≤ 57 / 729 := by
    apply le_of_tendsto' hl
    intro q
    have hc : (((range (729*q)).filter tripleZero).card : ℝ) ≤ 57 * (q : ℝ) := by
      have he := countPrefix_bound q
      rw [countPrefix_eq_card] at he
      exact_mod_cast he
    change (((range (729*q+2-2)).filter tripleZero).card : ℝ) / ((729*q+2 : ℕ) : ℝ) ≤ _
    rw [show 729*q+2-2 = 729*q by omega]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  norm_num at hle
