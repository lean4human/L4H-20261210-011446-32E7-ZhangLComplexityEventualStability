import Target

/-!
Eventual stability of ℓ-complexity.

Write `C m` for the complexity of `ℓ ^ m * n`. Every positive multiple of `ℓ` is the
value of `x + (x + ⋯)`, so these complexities are attained. An expression with `k`
leaves has value at most `ℓ ^ k`, hence `m ≤ C m`. Multiplying an optimal expression
by one more leaf gives `C (m + 1) ≤ C m + 1`. So `C m - m` is a nonincreasing sequence
of natural numbers. At an index `m₀` where it is least, it stays the same for every
later index, and that is exactly the membership `ℓ ^ m₀ * n ∈ A_ℓ`.
-/

/-- The expression `x + (x + ⋯)` with `k + 1` leaves. -/
def zh_sumx : ℕ → ZhangLComplexity.Expr
  | 0 => ZhangLComplexity.Expr.x
  | k + 1 => ZhangLComplexity.Expr.add ZhangLComplexity.Expr.x (zh_sumx k)

theorem zh_sumx_value (l k : ℕ) : ZhangLComplexity.value l (zh_sumx k) = (k + 1) * l := by
  induction k with
  | zero => simp [zh_sumx, ZhangLComplexity.value]
  | succ k ih =>
    simp only [zh_sumx, ZhangLComplexity.value, ih]
    ring

theorem zh_leaves_pos (e : ZhangLComplexity.Expr) : 1 ≤ e.leaves := by
  induction e with
  | x => simp [ZhangLComplexity.Expr.leaves]
  | add a b ha hb =>
    simp only [ZhangLComplexity.Expr.leaves]
    omega
  | mul a b ha hb =>
    simp only [ZhangLComplexity.Expr.leaves]
    omega

/-- An expression with `k` leaves has value at most `ℓ ^ k`. -/
theorem zh_value_le (l : ℕ) (hl : 2 ≤ l) (e : ZhangLComplexity.Expr) :
    ZhangLComplexity.value l e ≤ l ^ e.leaves := by
  induction e with
  | x => simp [ZhangLComplexity.value, ZhangLComplexity.Expr.leaves]
  | add a b ha hb =>
    simp only [ZhangLComplexity.value, ZhangLComplexity.Expr.leaves, pow_add]
    have h1 : 2 ≤ l ^ a.leaves :=
      le_trans hl (le_trans (le_of_eq (pow_one l).symm)
        (Nat.pow_le_pow_right (by omega) (zh_leaves_pos a)))
    have h2 : 2 ≤ l ^ b.leaves :=
      le_trans hl (le_trans (le_of_eq (pow_one l).symm)
        (Nat.pow_le_pow_right (by omega) (zh_leaves_pos b)))
    nlinarith
  | mul a b ha hb =>
    simp only [ZhangLComplexity.value, ZhangLComplexity.Expr.leaves, pow_add]
    exact Nat.mul_le_mul ha hb

/-- If some expression has value `N`, an optimal one exists. -/
theorem zh_mem {l N : ℕ} (h : ∃ e : ZhangLComplexity.Expr, ZhangLComplexity.value l e = N) :
    ∃ e : ZhangLComplexity.Expr, e.leaves = ZhangLComplexity.complexity l N ∧
      ZhangLComplexity.value l e = N := by
  obtain ⟨e, he⟩ := h
  have hne : {k | ∃ e : ZhangLComplexity.Expr, e.leaves = k ∧
      ZhangLComplexity.value l e = N}.Nonempty := ⟨e.leaves, e, rfl, he⟩
  unfold ZhangLComplexity.complexity
  exact Nat.sInf_mem hne

theorem zh_le {l N : ℕ} (e : ZhangLComplexity.Expr) (he : ZhangLComplexity.value l e = N) :
    ZhangLComplexity.complexity l N ≤ e.leaves := by
  unfold ZhangLComplexity.complexity
  exact Nat.sInf_le ⟨e, rfl, he⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro l hl n hn hdvd
  have hl2 : 2 ≤ l := hl
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hq
    omega)
  -- every `ℓ ^ m * n` is the value of some expression
  have hex : ∀ m, ∃ e : ZhangLComplexity.Expr, ZhangLComplexity.value l e = l ^ m * n := by
    intro m
    have hpos : 0 < l ^ m * q := Nat.mul_pos (pow_pos (by omega) m) hq0
    refine ⟨zh_sumx (l ^ m * q - 1), ?_⟩
    rw [zh_sumx_value, Nat.sub_add_cancel (show 1 ≤ l ^ m * q by omega), hq]
    ring
  -- lower bound `m ≤ C m`
  have hlow : ∀ m, m ≤ ZhangLComplexity.complexity l (l ^ m * n) := by
    intro m
    obtain ⟨e, hel, hev⟩ := zh_mem (hex m)
    have h1 := zh_value_le l hl2 e
    rw [hev, hel] at h1
    have h2 : l ^ m ≤ l ^ m * n := Nat.le_mul_of_pos_right _ hn
    by_contra hlt
    push_neg at hlt
    have h3 := Nat.pow_lt_pow_right (by omega : 1 < l) hlt
    exact lt_irrefl _ ((h2.trans h1).trans_lt h3)
  -- one more leaf suffices for one more factor `ℓ`
  have hup : ∀ m, ZhangLComplexity.complexity l (l ^ (m + 1) * n) ≤
      ZhangLComplexity.complexity l (l ^ m * n) + 1 := by
    intro m
    obtain ⟨e, hel, hev⟩ := zh_mem (hex m)
    have h := zh_le (l := l) (N := l ^ (m + 1) * n)
      (ZhangLComplexity.Expr.mul ZhangLComplexity.Expr.x e)
      (by simp only [ZhangLComplexity.value, hev]; ring)
    simp only [ZhangLComplexity.Expr.leaves, hel] at h
    omega
  -- an index where `C m - m` is least
  obtain ⟨m0, hmin⟩ : ∃ m0, ∀ m,
      ZhangLComplexity.complexity l (l ^ m0 * n) - m0 ≤
        ZhangLComplexity.complexity l (l ^ m * n) - m := by
    have hne : (Set.range fun m => ZhangLComplexity.complexity l (l ^ m * n) - m).Nonempty :=
      Set.range_nonempty _
    obtain ⟨m0, hm0⟩ := Nat.sInf_mem hne
    refine ⟨m0, fun m => ?_⟩
    have hle : sInf (Set.range fun m => ZhangLComplexity.complexity l (l ^ m * n) - m) ≤
        ZhangLComplexity.complexity l (l ^ m * n) - m := Nat.sInf_le (Set.mem_range_self m)
    have hm0' : ZhangLComplexity.complexity l (l ^ m0 * n) - m0 =
        sInf (Set.range fun m => ZhangLComplexity.complexity l (l ^ m * n) - m) := hm0
    omega
  -- from `m0` on, `C m - m` does not change
  have hfix : ∀ m, ZhangLComplexity.complexity l (l ^ (m0 + m) * n) - (m0 + m) =
      ZhangLComplexity.complexity l (l ^ m0 * n) - m0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hup (m0 + m)
      have h2 := hlow (m0 + m)
      have h3 := hlow (m0 + m + 1)
      have h4 := hmin (m0 + m + 1)
      rw [show m0 + (m + 1) = m0 + m + 1 by omega]
      omega
  refine ⟨m0, ?_⟩
  simp only [ZhangLComplexity.stableSet, Set.mem_setOf_eq]
  refine ⟨Nat.mul_pos (pow_pos (by omega) m0) hn, Dvd.dvd.mul_left ⟨q, hq⟩ _, ?_⟩
  intro m
  have e : l ^ m * (l ^ m0 * n) = l ^ (m0 + m) * n := by ring
  rw [e]
  have h1 := hfix m
  have h2 := hlow (m0 + m)
  have h3 := hlow m0
  omega
