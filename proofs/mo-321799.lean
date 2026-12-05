import OMAStatements.S_mo_321799

namespace OMA.P321799

open Function Finset OMA.S_mo_321799

universe u v

private lemma itS {A : Type u} [DecidableEq A] (f : A → A) (c : A) :
    ∀ k, ((update f c c)^[k]) c = c
  | 0 => rfl
  | k + 1 => by rw [iterate_succ_apply', itS f c k, update_self]

private lemma itN {A : Type u} [DecidableEq A] (f : A → A) (c x : A) :
    ∀ k, (∀ m < k, (f^[m]) x ≠ c) → ((update f c c)^[k]) x = (f^[k]) x
  | 0, _ => rfl
  | k + 1, h => by
    rw [iterate_succ_apply', iterate_succ_apply',
      itN f c x k (fun m hm => h m (Nat.lt_succ_of_lt hm)), update_of_ne (h k (Nat.lt_succ_self k))]

private lemma itG {A : Type u} (f : A → A) (d a : ℕ) (x : A)
    (h : (f^[a + d]) x = (f^[a]) x) (k : ℕ) (hk : a ≤ k) : (f^[k + d]) x = (f^[k]) x := by
  rw [show k + d = (k - a) + (a + d) by omega, iterate_add_apply, h, ← iterate_add_apply,
    show k - a + a = k by omega]

private lemma pHit {A : Type u} (f : A → A) (d a b L : ℕ) (x c : A)
    (hL : 0 < L) (hc : (f^[L]) c = c) (hax : (f^[a + d]) x = (f^[a]) x) (hbx : (f^[b]) x = c) :
    (f^[d]) c = c := by
  have hm : ∀ m, (f^[m * L]) c = c := fun m => by
    induction m with | zero => simp | succ m ih => rw [Nat.succ_mul, Nat.add_comm, iterate_add_apply, ih, hc]
  have hge : a ≤ b + a * L := by have := Nat.le_mul_of_pos_right a hL; omega
  have hh : (f^[b + a * L]) x = c := by rw [Nat.add_comm, iterate_add_apply, hbx, hm a]
  rw [← hh, ← iterate_add_apply, Nat.add_comm, itG f d a x hax _ hge]

private lemma sLt {A : Type u} [Fintype A] [DecidableEq A] {I : Type v} [Fintype I]
    (d : ℕ) (dp wt : I → ℕ) (hw : ∀ i, 0 < wt i) (f : A → A) (c : A) (i₀ : I)
    (hv : (f^[dp i₀ + d]) c ≠ (f^[dp i₀]) c)
    (hp : ∀ i x, (f^[dp i + d]) x = (f^[dp i]) x →
      ((update f c c)^[dp i + d]) x = ((update f c c)^[dp i]) x) :
    unaryScore d dp wt (update f c c) < unaryScore d dp wt f := by
  have hs (i : I) : univ.filter (fun x => ((update f c c)^[dp i + d]) x ≠ ((update f c c)^[dp i]) x) ⊆
      univ.filter (fun x => (f^[dp i + d]) x ≠ (f^[dp i]) x) := fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact fun h => hx (hp i x h)
  refine sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ (card_le_card (hs i)))
    ⟨i₀, mem_univ i₀, Nat.mul_lt_mul_of_pos_left (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs i₀, fun e => ?_⟩)) (hw i₀)⟩
  have hm : c ∈ univ.filter (fun x => (f^[dp i₀ + d]) x ≠ (f^[dp i₀]) x) := by simpa using hv
  rw [← e] at hm; simp only [mem_filter, mem_univ, true_and] at hm; exact hm (by rw [itS, itS])

private lemma uPart {A : Type u} [Fintype A] [DecidableEq A]
    (I : Type v) [Fintype I] (d : ℕ) (dp wt : I → ℕ) (hw : ∀ i, 0 < wt i) (f : A → A)
    (hm : ∀ x y, unaryScore d dp wt f ≤ unaryScore d dp wt (update f x y))
    (i₀ : I) (x₀ : A) : (f^[dp i₀ + d]) x₀ = (f^[dp i₀]) x₀ := by
  classical
  have hcyc : ∀ c L, 0 < L → (f^[L]) c = c → (f^[d]) c = c := fun c L hL hc => by
    by_contra hne
    exact absurd (hm c c) (not_le_of_gt (sLt d dp wt hw f c i₀
      (fun h => hne (pHit f d (dp i₀) 0 L c c hL hc h rfl))
      (fun i x hx => by
        have hno (m : ℕ) : (f^[m]) x ≠ c := fun h => hne (pHit f d (dp i) m L x c hL hc hx h)
        rw [itN f c x _ (fun m _ => hno m), itN f c x _ (fun m _ => hno m), hx])))
  have hex (x : A) : ∃ t, (f^[t + d]) x = (f^[t]) x := by
    have ep : ∃ p L, 0 < L ∧ (f^[L]) ((f^[p]) x) = (f^[p]) x := by
      by_contra hno
      have hi : Injective (fun k : Fin (Fintype.card A + 1) => (f^[k.1]) x) := fun i j hij => by
        by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · refine hno ⟨i.1, j.1 - i.1, by omega, ?_⟩
          rw [← iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega]; exact hij.symm
        · refine hno ⟨j.1, i.1 - j.1, by omega, ?_⟩
          rw [← iterate_add_apply, show i.1 - j.1 + j.1 = i.1 by omega]; exact hij
      have hc := card_le_card (subset_univ (univ.image fun k : Fin (Fintype.card A + 1) => (f^[k.1]) x))
      rw [card_image_of_injective _ hi, card_univ, card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨p, L, hL, hp⟩ := ep
    exact ⟨p, by rw [Nat.add_comm, iterate_add_apply, hcyc _ L hL hp]⟩
  let tl (x : A) := Nat.find (hex x)
  by_contra hbad
  have hx₀ : dp i₀ < tl x₀ := by
    by_contra h; exact hbad (itG f d (tl x₀) x₀ (Nat.find_spec (hex x₀)) (dp i₀) (by omega))
  have mx : ∀ s : Finset A, s.Nonempty → ∃ c ∈ s, ∀ y ∈ s, tl y ≤ tl c := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact absurd hs not_nonempty_empty
    | @insert a t _ ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨a, mem_singleton_self a, fun y hy => by rw [mem_singleton.1 hy]⟩
      · obtain ⟨c, hc, hmax⟩ := ih ht
        rcases le_total (tl a) (tl c) with h | h
        · exact ⟨c, mem_insert_of_mem hc, fun y hy => (mem_insert.1 hy).elim (fun e => e ▸ h) (hmax y)⟩
        · exact ⟨a, mem_insert_self a t, fun y hy => (mem_insert.1 hy).elim (fun e => e ▸ le_rfl) (fun hy => (hmax y hy).trans h)⟩
  obtain ⟨c, _, hcm⟩ := mx univ ⟨x₀, mem_univ x₀⟩
  have htc : dp i₀ < tl c := lt_of_lt_of_le hx₀ (hcm x₀ (mem_univ x₀))
  have hind (y : A) : f y ≠ c := fun hy => by
    have hyle := hcm y (mem_univ y); have hs : (f^[tl y + d]) y = (f^[tl y]) y := Nat.find_spec (hex y)
    rcases Nat.eq_zero_or_pos (tl y) with h0 | hpos
    · rw [h0, Nat.zero_add] at hs
      have : tl c ≤ 0 := Nat.find_min' (hex c) (by
        simp only [Nat.zero_add, iterate_zero, id_eq]
        rw [← hy, ← iterate_succ_apply f d y, iterate_succ_apply' f d y, hs]; rfl)
      omega
    · have : tl c ≤ tl y - 1 := Nat.find_min' (hex c) (by
        rw [← hy, ← iterate_succ_apply f (tl y - 1 + d) y, ← iterate_succ_apply f (tl y - 1) y,
          show (tl y - 1 + d).succ = tl y + d by omega, show (tl y - 1).succ = tl y by omega, hs])
      omega
  exact absurd (hm c c) (not_le_of_gt (sLt d dp wt hw f c i₀ (Nat.find_min (hex c) htc)
    (fun i x hx => by
      by_cases hxc : x = c
      · subst hxc; rw [itS, itS]
      · have hno (m : ℕ) : (f^[m]) x ≠ c := by
          cases m with | zero => exact hxc | succ m => rw [iterate_succ_apply']; exact hind _
        rw [itN f c x _ (fun m _ => hno m), itN f c x _ (fun m _ => hno m), hx])))

private def m3 : Fin 3 × Fin 3 → Fin 3
  | (0, 2) | (1, 0) | (2, 0) | (2, 1) => 2 | _ => 0

private def mn (n : ℕ) (t : Fin n × Fin n) : Fin n := min t.1 t.2

private lemma fLe {A : Type*} [Fintype A] {B : Type*} [DecidableEq B]
    {f₁ g₁ f₂ g₂ : A → B} (h : ∀ x, f₁ x ≠ g₁ x → f₂ x ≠ g₂ x) :
    failures f₁ g₁ ≤ failures f₂ g₂ :=
  card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h x hx

private lemma fLe1 {A : Type*} [Fintype A] [DecidableEq A] {B : Type*} [DecidableEq B]
    {f₁ g₁ f₂ g₂ : A → B} (a : A) (h : ∀ x, x ≠ a → f₁ x ≠ g₁ x → f₂ x ≠ g₂ x) :
    failures f₁ g₁ ≤ failures f₂ g₂ + 1 :=
  (card_le_card fun x hx => by
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
    exact (em (x = a)).imp_right fun hne => h x hne hx).trans (card_insert_le _ _)

private lemma lStrict (n : ℕ) (hn : 2 ≤ n) (t : Fin n × Fin n) (y : Fin n) (hy : y ≠ mn n t) :
    latticeScore (mn n) (mn n) < latticeScore (update (mn n) t y) (mn n) := by
  rcases t with ⟨a, b⟩
  set m := mn n; set m' := update m (a, b) y
  have hC0 : failures m (fun p => m p.swap) = 0 := by simp [failures, m, mn, min_comm]
  have hI0 : failures (fun x => m (x, x)) id = 0 := by simp [failures, m, mn]
  have hA0 : assocScore m = 0 := by simp [assocScore, failures, m, mn, min_assoc]
  let f7 (g : Fin n × Fin n → Fin n) := failures (fun p => m (g p, p.1)) Prod.fst
  let f8 (g : Fin n × Fin n → Fin n) := failures (fun p => g (m p, p.1)) Prod.fst
  unfold latticeScore
  simp only [Fintype.card_fin, hC0, hI0, hA0, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  change n * f7 m + n * f8 m < n * failures m' (fun p => m' p.swap) +
    n ^ 2 * failures (fun x => m' (x, x)) id + assocScore m' + n * f7 m' + n * f8 m'
  by_cases hab : a = b
  · subst hab
    have hya : y ≠ a := by simpa [m, mn] using hy
    have hI : 1 ≤ failures (fun x => m' (x, x)) id := card_pos.2 ⟨a, by simp [m', hya]⟩
    have h7 : f7 m ≤ f7 m' := fLe fun p hp => by
      have hne : p ≠ (a, a) := fun e => hp (by subst e; simp [m, mn])
      simpa [m', update_of_ne hne] using hp
    have h8 : f8 m ≤ f8 m' := fLe fun p hp => by
      have hne : (m p, p.1) ≠ (a, a) := fun e => hp (by
        rcases Prod.mk.inj e with ⟨h1, h2⟩; simp [h1, h2, m, mn])
      simpa [m', update_of_ne hne] using hp
    have := Nat.one_le_pow 2 n (by omega); have := Nat.le_mul_of_pos_right (n ^ 2) hI
    have := Nat.mul_le_mul_left n h7; have := Nat.mul_le_mul_left n h8; omega
  · have hC : 2 ≤ failures m' (fun p => m' p.swap) := by
      have hba : (b, a) ≠ (a, b) := fun h => hab (congrArg Prod.fst h).symm
      have hy' : y ≠ min a b := hy
      have hc := card_le_card (show ({(a, b), (b, a)} : Finset (Fin n × Fin n)) ⊆
          univ.filter (fun p => m' p ≠ m' p.swap) from fun p hp => by
        simp only [mem_insert, mem_singleton] at hp; simp only [mem_filter, mem_univ, true_and]
        rcases hp with rfl | rfl
        · simpa [m', update_self, update_of_ne hba, m, mn, min_comm] using hy'
        · simpa [m', update_self, update_of_ne hba, m, mn, min_comm] using hy'.symm)
      rwa [card_pair hba.symm] at hc
    have h78 : f7 m + f8 m ≤ f7 m' + f8 m' + 1 := by
      by_cases hlt : a < b
      · have h7 : f7 m ≤ f7 m' := fLe fun p hp => by
          have hne : p ≠ (a, b) := fun e => hp (by subst e; simp [m, mn, min_eq_left (le_of_lt hlt)])
          simpa [m', update_of_ne hne] using hp
        have h8 : f8 m ≤ f8 m' + 1 := fLe1 (b, a) fun p he hp => by
          have hne : (m p, p.1) ≠ (a, b) := fun e => by
            rcases Prod.mk.inj e with ⟨h1, h2⟩
            have hm : min b p.2 = a := by simpa [m, mn, h2] using h1
            exact he (Prod.ext h2 (by
              rcases min_choice b p.2 with h | h
              · exact absurd (h.symm.trans hm) (ne_of_gt hlt)
              · exact h.symm.trans hm))
          simpa [m', update_of_ne hne] using hp
        omega
      · have hgt : b < a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab)
        have h7 : f7 m ≤ f7 m' + 1 := fLe1 (a, b) fun p he hp => by simpa [m', update_of_ne he] using hp
        have h8 : f8 m ≤ f8 m' := fLe fun p hp => by
          have hne : (m p, p.1) ≠ (a, b) := fun e => not_lt_of_ge (by
            rcases Prod.mk.inj e with ⟨h1, h2⟩; rw [← h1, ← h2]; exact min_le_left p.1 p.2) hgt
          simpa [m', update_of_ne hne] using hp
        omega
    have hCm : 2 * n ≤ n * failures m' (fun p => m' p.swap) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hC
    have h78m := Nat.mul_le_mul_left n h78
    simp only [Nat.mul_add, Nat.mul_one] at h78m; omega

end OMA.P321799

open Function OMA.S_mo_321799 OMA.P321799 in
theorem OMA.solution : type_of% @OMA.S_mo_321799.main :=
  ⟨fun _ _ _ I _ d dp wt hw f hm i x => uPart I d dp wt hw f hm i x,
   ⟨m3, by decide⟩,
   fun n hn => ⟨mn n, mn n, by
      unfold latticeScore; dsimp only; rw [Fintype.card_fin]
      have h1 : 0 < failures (fun t : Fin n × Fin n => mn n (mn n t, t.1)) (fun t => t.1) :=
        Finset.card_pos.2 ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp [mn]⟩
      have := Nat.mul_pos (show 0 < n by omega) h1; omega,
    lStrict n hn, fun t y hy => by
      have : latticeScore (mn n) (update (mn n) t y) = latticeScore (update (mn n) t y) (mn n) := by
        unfold latticeScore; dsimp only; omega
      rw [this]; exact lStrict n hn t y hy⟩⟩
