import PEqualNP.Defs

/- The four-by-four lower proof is adapted from L_meta_8955,
   lean/PEqualNP/Outside/L_meta_8955.lean at commit 06ffef74ecbdb540e5f68a4e440946531f7e98ac. -/

namespace PEqualNP.Outside.V_meta_124468__k15

namespace PriorCore

-- The live-set notions (section Live) are those of the merged L_meta_8955 (which follows
-- L-meta-1449), Apache-2.0. The rest is new: AND and OR only, on the cells of a bipartite graph.

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


-- AND and OR only. A word holds a wire's values on 60 pairs (a true cell, a false cell): bit i the
-- true cell of pair i, bit 60 + i its false cell. The target is 1 on every true cell and 0 on
-- every false cell.
abbrev W := BitVec 120
def ops (x y : W) : List W := [x &&& y, x ||| y]
-- the pairs a word has in the right order: 1 on the true cell, 0 on the false cell
def sep (x : W) : BitVec 60 := x.setWidth 60 &&& ~~~((x >>> 60).setWidth 60)
def cuts (ws : List W) : BitVec 60 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 60) ++ (-1 : BitVec 60)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 60) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (60 + i.val) = false

theorem ops_differs (i : Fin 60) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 60) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 60 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 60) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 60)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc


-- The search, written for the checker's evaluator: words are plain
-- numbers, every loop is a recursor, and each state is rebuilt from closed numerals before the
-- search below it is asked for, so a state met twice is answered from the evaluator's own table.
noncomputable section Fast

def M60 : ℕ := 0xfffffffffffffff
def P60 : ℕ := 0x1000000000000000

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 60) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

-- force a word: the continuation receives a closed numeral
def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

-- reverse `xs` onto `acc`, then continue
def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

-- insert into an ascending list, then continue
def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

-- no slack: both operands leave the live set
def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

-- with slack: an operand may stay
def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

-- the second operand runs over `rest`; `mid` holds the words between the operands, reversed
def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

-- the first operand runs over `ws`; `pre` holds the words before it, reversed
def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

-- the same in plain style, for the proofs and for the first step
def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

-- The numbers are the values of the bit-vector words; the plain-style children cover the live
-- steps of the bit-vector search.
noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 60).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

-- the first step is laid out as a list, so that it can be checked in several parts
def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

-- sort a list by insertion (every word forced), then continue
def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

-- a state of the first step, sorted, has no run below it
def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

-- A circuit of AND and OR gates of at most two inputs that is right on every sampled cell gives a
-- build of the target from the vertex words, with one step for a gate at most.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 120 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 120 = BitVec.allOnes 120 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 120 ||| x = BitVec.allOnes 120 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 120) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 120) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 120) : (0 : W)[k.val] = false := by
  change (0#120)[k.val] = false
  simp

theorem bit_ones (k : Fin 120) : (BitVec.allOnes 120)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 120)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 120) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 120 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 120) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

-- the vertex words, the cell of each of the 120 positions, and the graph
def inputs : List W := [0x88110000408125000000ffc0000ff, 0x4108002040816080007ff000007f00, 0x8000210481320403ff8000003f8000, 0x3676cedb3a44892c00000003c00000, 0x88110000408125c0780f003c18300, 0x1012024808408020780f003c060c03, 0x432c44a152816183800001c038001c, 0xa440a916a1360c0000700e000070e0]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 0, 3, 0, 1, 3, 0, 2, 3, 0, 1, 1, 3, 1, 2, 3, 0, 2, 2, 3, 1, 2, 3, 0, 3, 3, 3, 1, 2, 3, 3, 2, 3, 3, 1, 3, 3, 2, 3, 3, 3, 0, 2, 3, 3, 0, 3, 3, 1, 3, 3, 3, 0, 1, 3, 3, 0, 3, 3, 1, 2]

def cellV : List ℕ := [1, 1, 2, 2, 2, 3, 3, 3, 0, 0, 1, 1, 3, 3, 3, 0, 0, 1, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1, 0, 2, 2, 0, 3, 3, 0, 2, 2, 1, 2, 3, 3, 0, 3, 3, 1, 2, 3, 2, 0, 1, 2, 3, 2, 3, 2, 3, 3, 1, 3, 2, 1, 2, 3, 1, 2, 3, 0, 3, 2, 3, 0, 1, 2, 2, 1, 2, 3, 0, 2, 2, 3, 0, 1, 3, 2, 3]

def uOf (k : Fin 120) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 120) : Fin 4 := Fin.ofNat 4 (cellV.getD k.val 0)

def graph (u : Fin 4) (v : Fin 4) : Bool := (6078 : ℕ).testBit (4 * u.val + v.val)

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 120,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 120, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 120,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

-- No build of 10 steps reaches the target from the vertex words: no vertex word is the target,
-- and the search fails below every state of the first step.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (9 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    ((allKids 9 (inputs.map BitVec.toNat)).take 8).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 8).take 5).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 13).take 13).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 26).take 4).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 30).take 11).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 41).take 5).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 46).take 8).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 9 (inputs.map BitVec.toNat)).drop 54).take 10).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    ((allKids 9 (inputs.map BitVec.toNat)).drop 64).all (dead 9) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem kids_ok : (allKids 9 (inputs.map BitVec.toNat)).all (dead 9) = true :=
  all_first (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 8 part_0 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 8 5 13 rfl part_1 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 13 13 26 rfl part_2 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 26 4 30 rfl part_3 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 30 11 41 rfl part_4 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 41 5 46 rfl part_5 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 46 8 54 rfl part_6 (all_next (dead 9) (allKids 9 (inputs.map BitVec.toNat)) 54 10 64 rfl part_7 (part_8))))))))

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 10 :=
  no_rep 10 (refute 9 inputs (by decide) roots_ok kids_ok target rfl)

end PriorCore

theorem PriorCore : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 4 => (6078 : ℕ).testBit (4 * u.val + v.val)) 10 :=
  PriorCore.main



namespace TableFlow

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev W := BitVec 300
def ones : W := BitVec.allOnes 300
def neg (a : W) : W := ~~~a
def bin (op : Bool) (a b : W) : W := if op then a &&& b else a ||| b

inductive Flow (raw : Finset W) : Finset W → Nat → Nat → W → Prop where
  | done (w : W) : Flow raw {w} 0 0 w
  | unary {a : W} {r : Finset W} {k u : Nat} {t : W}
      (fresh : neg a ∉ insert a r) (newRaw : neg a ∉ raw)
      (nonzero : neg a ≠ 0) (nonfull : neg a ≠ ones)
      (tail : Flow raw (insert (neg a) r) k u t) :
      Flow raw (insert a r) (k+1) (u+1) t
  | binary {o : Bool} {a b : W} {r : Finset W} {k u : Nat} {t : W}
      (diff : a ≠ b) (fresh : bin o a b ∉ insert a (insert b r))
      (newRaw : bin o a b ∉ raw) (nonzero : bin o a b ≠ 0) (nonfull : bin o a b ≠ ones)
      (tail : Flow raw (insert (bin o a b) r) k u t) :
      Flow raw (insert a (insert b r)) (k+1) u t

def wordOp : GateOp → List W → W
  | .and, xs => xs.foldr (· &&& ·) ones
  | .or, xs => xs.foldr (· ||| ·) 0
  | .not, xs => neg (xs.headD 0)
  | _, _ => 0

def gate (g : Gate) (w : List W) : W := wordOp g.op (g.inputs.map fun i => w.getD i 0)
def step (w : List W) (g : Gate) := w ++ [gate g w]
def result (gs : List Gate) (w : List W) (o : Nat) := (gs.foldl step w).getD o 0
def Clean (w : W) := w ≠ 0 ∧ w ≠ ones
def Allowed (gs : List Gate) := ∀ g ∈ gs,
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

theorem getMem {S : Finset W} {w : List W} (hw : ∀ f ∈ w, f ∈ S) (z : (0 : W) ∈ S) (i : Nat) :
    w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact z
  | some v =>
    obtain ⟨h',e⟩ := List.getElem?_eq_some_iff.mp h
    exact hw _ (e ▸ List.getElem_mem h')

theorem andTop (w : W) : w &&& ones = w := BitVec.and_allOnes
theorem orBot (w : W) : w ||| 0 = w := by simp
theorem topAnd (w : W) : ones &&& w = w := by rw [BitVec.and_comm,andTop]
theorem topOr (w : W) : ones ||| w = ones := BitVec.allOnes_or

theorem binClean {S : Finset W} {a b : W} {o : Bool} (ha : a ∈ S) (hb : b ∈ S)
    (_z : (0 : W) ∈ S) (_one : ones ∈ S) (fresh : bin o a b ∉ S) : Clean a ∧ Clean b ∧ a ≠ b := by
  have a0 : a ≠ 0 := by
    rintro rfl; cases o <;> simp [bin] at fresh <;> contradiction
  have a1 : a ≠ ones := by
    rintro rfl; cases o <;> simp [bin,topOr,topAnd] at fresh <;> contradiction
  have swap : bin o a b = bin o b a := by cases o <;> simp [bin,BitVec.or_comm,BitVec.and_comm]
  have b0 : b ≠ 0 := by
    rintro rfl; rw [swap] at fresh; cases o <;> simp [bin] at fresh <;> contradiction
  have b1 : b ≠ ones := by
    rintro rfl; rw [swap] at fresh; cases o <;> simp [bin,topOr,topAnd] at fresh <;> contradiction
  refine ⟨⟨a0,a1⟩,⟨b0,b1⟩,?_⟩
  rintro rfl; cases o <;> simp [bin] at fresh <;> contradiction


end TableFlow

namespace TableFlowBounds

open TableFlow

abbrev H := BitVec 150
def target : W := (BitVec.allOnes 150) ++ (0 : H)
theorem invariant {raw p k u t} (h : Flow raw p k u t) (I : W → Prop)
    (binOK : ∀ o a b, I a → I b → I (bin o a b))
    (negOK : 0 < u → ∀ a, I a → I (neg a)) (start : ∀ a ∈ p, I a) : I t := by
  induction h with
  | done w => exact start w (Finset.mem_singleton_self w)
  | @unary a r k u t fresh nr nz nf tail ih =>
    apply ih (fun h' => negOK (by omega))
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hh
    · exact negOK (by omega) _ (start a (Finset.mem_insert_self ..))
    · exact start _ (Finset.mem_insert_of_mem hh)
  | @binary o a b r k u t diff fresh nr nz nf tail ih =>
    apply ih negOK
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hh
    · exact binOK o a b (start _ (Finset.mem_insert_self ..)) (start _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
    · exact start _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))


end TableFlowBounds

namespace TableData

open TableFlow TableFlowBounds

def mkW (a b c d e f g : Nat) : W := BitVec.ofNat 300
  ((((((((((((a <<< 48) + b) <<< 48) + c) <<< 48) + d) <<< 48) + e) <<< 48) + f) <<< 48) + g)

theorem nonconstant : Clean target := by unfold Clean; decide


end TableData

namespace TableFlowRoot

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds

theorem readBit (ws : List W) (j i : Nat) : (ws.getD j 0).getLsbD i =
    (ws.map (fun w => w.getLsbD i)).getD j false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases e : ws[j]? with
  | none => exact BitVec.getLsbD_zero
  | some a => rfl

theorem wordBit (op : GateOp) (ops : op=.and ∨ op=.or ∨ op=.not) (xs : List W)
    (i : Nat) (hi : i<300) : (wordOp op xs).getLsbD i = op.eval (xs.map (fun w => w.getLsbD i)) := by
  rcases ops with rfl | rfl | rfl
  · induction xs with
    | nil => change ones.getLsbD i = true; exact (BitVec.getLsbD_allOnes.trans (decide_eq_true hi))
    | cons a as ih =>
      change (a &&& wordOp .and as).getLsbD i = _
      simp only [BitVec.getLsbD_and,ih,GateOp.eval,List.map_cons,List.all_cons,id_eq]
  · induction xs with
    | nil => exact BitVec.getLsbD_zero
    | cons a as ih =>
      change (a ||| wordOp .or as).getLsbD i = _
      simp only [BitVec.getLsbD_or,ih,GateOp.eval,List.map_cons,List.any_cons,id_eq]
  · cases xs with
    | nil =>
      change (~~~(0 : W)).getLsbD i = true
      rw [BitVec.getLsbD_not]; simp only [decide_eq_true hi,Bool.true_and]
      have h : (0 : W).getLsbD i = false := BitVec.getLsbD_zero
      rw [h]; rfl
    | cons a as => simp [wordOp,neg,GateOp.eval,hi]

theorem gateBit (g : Gate) (op : g.op=.and ∨ g.op=.or ∨ g.op=.not)
    (ws : List W) (i : Nat) (hi : i<300) : (gate g ws).getLsbD i =
    g.op.eval (g.inputs.map fun j => (ws.map (fun w => w.getLsbD i)).getD j false) := by
  unfold gate
  rw [wordBit _ op _ i hi,List.map_map]
  simp only [Function.comp_def,readBit]

theorem foldBit (gs : List Gate) (ok : Allowed gs) (ws : List W) (i : Nat) (hi : i<300) :
    (gs.foldl step ws).map (fun w => w.getLsbD i) =
    gs.foldl (fun q g => q ++ [g.op.eval (g.inputs.map (fun j => q.getD j false))]) (ws.map (fun w => w.getLsbD i)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    have good : Allowed gs := fun f hf => ok f (List.mem_cons_of_mem _ hf)
    simp only [List.foldl_cons,ih good,step,List.map_append,List.map_cons,List.map_nil,
      gateBit _ (ok _ (List.mem_cons_self ..)).1 _ _ hi]


end TableFlowRoot

namespace MonoTableFlow

open PEqualNP.CircuitLowerBounds
open TableFlow TableFlowBounds

def Mono (gs : List Gate) : Prop := ∀ g ∈ gs,
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem allowed {gs : List Gate} (h : Mono gs) : Allowed gs := by
  intro g hg
  obtain ⟨op,arity⟩ := h g hg
  exact ⟨op.elim Or.inl (fun e => Or.inr (Or.inl e)),arity⟩

theorem firstBinary {S : Finset W} (g : Gate) (w : List W)
    (hw : ∀ f ∈ w, f ∈ S) (z : (0 : W) ∈ S) (one : ones ∈ S)
    (ok : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (fresh : gate g w ∉ S) :
    ∃ o a b, a ∈ S ∧ b ∈ S ∧ gate g w = bin o a b := by
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,le⟩ := ok
  change op = .and ∨ op = .or at ops
  change args.length ≤ 2 at le
  have h := getMem hw z
  rcases ops with rfl | rfl
  · cases args with
    | nil => exact (fresh one).elim
    | cons a as => cases as with
      | nil => simp [gate,wordOp,andTop] at fresh; exact (fresh (h a)).elim
      | cons b bs => cases bs with
        | nil => exact ⟨true,_,_,h a,h b,by simp [gate,wordOp,bin,andTop]⟩
        | cons e es => simp at le
  · cases args with
    | nil => exact (fresh z).elim
    | cons a as => cases as with
      | nil => simp [gate,wordOp] at fresh; exact (fresh (h a)).elim
      | cons b bs => cases bs with
        | nil => exact ⟨false,_,_,h a,h b,by simp [gate,wordOp,bin]⟩
        | cons e es => simp at le

theorem make (raw : Finset W) (gs : List Gate) (o : Nat) (ok : Mono gs)
    (w : List W) (S : Finset W) (sr : raw ⊆ S) (z : (0 : W) ∈ S) (one : ones ∈ S)
    (hw : ∀ f ∈ w, f ∈ S) (nc : Clean (result gs w o)) :
    ∃ (p : Finset W) (k : Nat), p ⊆ S ∧ (∀ f ∈ p, Clean f) ∧
      k ≤ gs.length ∧ Flow raw p k 0 (result gs w o) := by
  induction gs generalizing w S with
  | nil =>
    let v := result [] w o
    refine ⟨{v},0,Finset.singleton_subset_iff.mpr (getMem hw z o),?_,by simp,.done v⟩
    simpa only [Finset.mem_singleton,forall_eq] using nc
  | cons g gs ih =>
    let v := gate g w
    have keep : S ⊆ insert v S := Finset.subset_insert _ _
    have hw' : ∀ f ∈ step w g, f ∈ insert v S := by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact keep (hw _ h)
      · exact (List.mem_singleton.mp h) ▸ Finset.mem_insert_self _ _
    have ok' : Mono gs := fun f hf => ok f (List.mem_cons_of_mem _ hf)
    obtain ⟨p,k,sub,clean,small,flow⟩ := ih ok' (step w g) (insert v S) (sr.trans keep)
      (keep z) (keep one) hw' nc
    by_cases already : p ⊆ S
    · exact ⟨p,k,already,clean,by simpa using Nat.le_succ_of_le small,flow⟩
    have hv : v ∈ p := by
      by_contra h; apply already; intro f hf
      exact (Finset.mem_insert.mp (sub hf)).resolve_left (fun e => h (e ▸ hf))
    have fresh : v ∉ S := by
      intro hh; apply already; intro f hf; rcases Finset.mem_insert.mp (sub hf) with rfl | h
      · exact hh
      · exact h
    let r := p.erase v
    have rs : r ⊆ S := by
      intro f hf; obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hf
      exact (Finset.mem_insert.mp (sub hm)).resolve_left hne
    have rc : ∀ f ∈ r, Clean f := fun f hf => clean f (Finset.mem_of_mem_erase hf)
    have rep : insert v r = p := Finset.insert_erase hv
    have ft : Flow raw (insert v r) k 0 (result gs (step w g) o) := rep ▸ flow
    have cleanV := clean v hv
    have outRaw : v ∉ raw := fun h => fresh (sr h)
    obtain ⟨op,a,b,ha,hb,eq⟩ := firstBinary g w hw z one (ok _ (List.mem_cons_self ..)) fresh
    change v = bin op a b at eq
    have fc : bin op a b ∉ S := eq ▸ fresh
    obtain ⟨ac,bc,diff⟩ := binClean ha hb z one fc
    have ss : insert a (insert b r) ⊆ S := Finset.insert_subset ha (Finset.insert_subset hb rs)
    refine ⟨insert a (insert b r),k+1,ss,?_,by simpa using Nat.succ_le_succ small,?_⟩
    · intro f hf; rcases Finset.mem_insert.mp hf with rfl | h
      · exact ac
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact bc
        · exact rc _ h
    · rw [eq] at ft outRaw cleanV
      exact .binary diff (fun h => fc (ss h)) outRaw cleanV.1 cleanV.2 ft

theorem root (gs : List Gate) (o : Nat) (raw : List W) (hm : Mono gs)
    (nc : Clean (result gs raw o)) :
    ∃ (p : Finset W) (k : Nat), p ⊆ raw.toFinset ∧ k ≤ gs.length ∧
      Flow raw.toFinset p k 0 (result gs raw o) := by
  let S := insert (0 : W) (insert ones raw.toFinset)
  have sr : raw.toFinset ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  obtain ⟨p,k,ps,clean,le,flow⟩ := make raw.toFinset gs o hm raw S sr (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (fun _ h => sr (List.mem_toFinset.mpr h)) nc
  refine ⟨p,k,?_,le,flow⟩
  intro w hw
  rcases Finset.mem_insert.mp (ps hw) with h | h
  · exact ((clean w hw).1 h).elim
  · exact (Finset.mem_insert.mp h).resolve_left (clean w hw).2

theorem directed {raw p k t} (h : Flow raw p k 0 t) (i j : Nat)
    (hi : t.getLsbD i = true) (hj : t.getLsbD j = false) :
    ∃ w ∈ p, w.getLsbD i = true ∧ w.getLsbD j = false := by
  by_contra! none
  let I := fun (w : W) => w.getLsbD i = true → w.getLsbD j = true
  have hb : ∀ o a b, I a → I b → I (bin o a b) := by
    intro o a b ha hbb
    cases o <;> simp only [I,bin,Bool.false_eq_true,↓reduceIte,BitVec.getLsbD_and,BitVec.getLsbD_or,
      Bool.and_eq_true,Bool.or_eq_true] at * <;> tauto
  have st : ∀ w ∈ p,I w := by
    intro w hw hn; simpa using none w hw hn
  have out := invariant h I hb (fun bad => by omega) st
  have clash := out hi
  simp [hj] at clash


end MonoTableFlow

namespace MonoTableTrim

open TableFlow

inductive Reach : Finset W → Nat → W → Prop where
  | done {s : Finset W} {w : W} (hw : w ∈ s) : Reach s 0 w
  | next {s : Finset W} {o : Bool} {a b : W} {k : Nat} {t : W}
      (ha : a ∈ s) (hb : b ∈ s) (tail : Reach (insert (bin o a b) s) k t) : Reach s (k+1) t

theorem weaken {s k t} (h : Reach s k t) {s' : Finset W} (sub : s ⊆ s') : Reach s' k t := by
  induction h generalizing s' with
  | done hw => exact .done (sub hw)
  | next ha hb tail ih => exact .next (sub ha) (sub hb) (ih (Finset.insert_subset_insert _ sub))

def trivialWire (w : W) := w = 0 ∨ w = ones
instance (w : W) : Decidable (trivialWire w) := inferInstanceAs (Decidable (w = 0 ∨ w = ones))
def dead (f : W → W) (s : Finset W) := (s.filter fun w => trivialWire (f w)).card
def projected (f : W → W) (s : Finset W) := insert 0 (insert ones (s.image f))

theorem deadLe (f : W → W) (a : W) (s : Finset W) :
    dead f (insert a s) ≤ dead f s + (if trivialWire (f a) then 1 else 0) := by
  by_cases h : trivialWire (f a)
  · simpa [dead,Finset.filter_insert,h] using Finset.card_insert_le a (s.filter fun x => trivialWire (f x))
  · simp [dead,Finset.filter_insert,h]

theorem deadExact (f : W → W) (a : W) (s : Finset W) (ha : a ∉ s) :
    dead f (insert a s) = dead f s + (if trivialWire (f a) then 1 else 0) := by
  by_cases h : trivialWire (f a) <;> simp [dead,Finset.filter_insert,h,ha]

theorem projectedInsert (f : W → W) (a : W) (s : Finset W) :
    projected f (insert a s) = insert (f a) (projected f s) := by
  ext w
  simp only [projected,Finset.image_insert,Finset.mem_insert]
  tauto

theorem constBin (o : Bool) {a b : W} (ha : trivialWire a) (hb : trivialWire b) :
    trivialWire (bin o a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases o <;>
    simp [trivialWire,bin,orBot,andTop,topAnd,topOr]

theorem freeBin (s : Finset W) {o : Bool} {a b : W}
    (z : (0 : W) ∈ s) (one : ones ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (cheap : trivialWire (bin o a b) ∨ trivialWire a ∨ trivialWire b) : bin o a b ∈ s := by
  rcases cheap with (v | v) | ((rfl | rfl) | (rfl | rfl))
  · exact v ▸ z
  · exact v ▸ one
  all_goals cases o <;> simp_all [bin,orBot,andTop,topAnd,topOr]
  rw [BitVec.or_comm,topOr]
  exact hb

theorem trim {raw p k u t} (h : Flow raw p k u t) (hz : u=0) (f : W → W)
    (mapBin : ∀ o a b, f (bin o a b) = bin o (f a) (f b))
    (live : ¬trivialWire (f t)) :
    ∃ m, m + dead f p ≤ k ∧ Reach (projected f p) m (f t) := by
  induction h with
  | done w =>
    refine ⟨0,?_,.done ?_⟩
    · simp [dead,live]
    · simp [projected]
  | unary => omega
  | @binary o a b r k u t diff fresh nr nz no tail ih =>
    let v := bin o a b
    have nf : v ∉ r := fun hh => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))
    obtain ⟨m,bound,reaches⟩ := ih hz live
    change m + dead f (insert v r) ≤ k at bound
    rw [deadExact f v r nf] at bound
    have ap := deadLe f a (insert b r)
    have bp := deadLe f b r
    rw [projectedInsert,mapBin] at reaches
    let s := projected f (insert a (insert b r))
    have shape : s = insert (f a) (insert (f b) (projected f r)) := by
      simp only [s,projectedInsert]
    have ha : f a ∈ s := shape ▸ Finset.mem_insert_self ..
    have hb : f b ∈ s := shape ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have sr : projected f r ⊆ s := by rw [shape]; exact fun _ hh => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh)
    by_cases cheap : trivialWire (f v) ∨ trivialWire (f a) ∨ trivialWire (f b)
    · have ch : trivialWire (bin o (f a) (f b)) ∨ trivialWire (f a) ∨ trivialWire (f b) := by
        simpa only [v,mapBin] using cheap
      have free := freeBin s (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) ha hb ch
      refine ⟨m,?_,weaken reaches (Finset.insert_subset free sr)⟩
      have casesOK : trivialWire (f a) → trivialWire (f b) → trivialWire (f v) := by
        intro aa bb; rw [show f v = bin o (f a) (f b) from mapBin ..]; exact constBin o aa bb
      by_cases va : trivialWire (f a) <;> by_cases vb : trivialWire (f b) <;> by_cases vv : trivialWire (f v) <;>
        simp_all only [↓reduceIte] <;> omega
    · have nva : ¬trivialWire (f a) := fun hh => cheap (Or.inr (Or.inl hh))
      have nvb : ¬trivialWire (f b) := fun hh => cheap (Or.inr (Or.inr hh))
      have nvv : ¬trivialWire (f v) := fun hh => cheap (Or.inl hh)
      refine ⟨m+1,?_,.next ha hb (weaken reaches (Finset.insert_subset_insert _ sr))⟩
      simp only [nva,nvb,nvv,↓reduceIte] at bound ap bp
      omega

theorem normalize {s n t} (h : Reach s n t) (raw : Finset W) (sr : raw ⊆ s)
    (z : (0 : W) ∈ s) (one : ones ∈ s) (nc : Clean t) :
    ∃ (p : Finset W) (k : Nat), p ⊆ s ∧ (∀ w ∈ p, Clean w) ∧ k ≤ n ∧ Flow raw p k 0 t := by
  induction h with
  | @done s w hw =>
    refine ⟨{w},0,Finset.singleton_subset_iff.mpr hw,?_,by omega,.done w⟩
    simpa only [Finset.mem_singleton,forall_eq] using nc
  | @next s o a b k t ha hb tail ih =>
    let v := bin o a b
    have extS : s ⊆ insert v s := Finset.subset_insert _ _
    obtain ⟨p,j,sub,clean,le,flow⟩ := ih (sr.trans extS) (extS z) (extS one) nc
    by_cases already : p ⊆ s
    · exact ⟨p,j,already,clean,by omega,flow⟩
    have hv : v ∈ p := by
      by_contra no; apply already; intro w hw
      exact (Finset.mem_insert.mp (sub hw)).resolve_left (fun eq => no (by simpa only [eq] using hw))
    have fresh : v ∉ s := by
      intro hs; apply already; intro w hw; rcases Finset.mem_insert.mp (sub hw) with rfl | hh
      · exact hs
      · exact hh
    let r := p.erase v
    have rs : r ⊆ s := by
      intro w hw; obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hw
      exact (Finset.mem_insert.mp (sub mem)).resolve_left diff
    have avail : insert a (insert b r) ⊆ s := Finset.insert_subset ha (Finset.insert_subset hb rs)
    obtain ⟨ac,bc,diff⟩ := binClean ha hb z one fresh
    have replace : insert v r = p := Finset.insert_erase hv
    refine ⟨insert a (insert b r),j+1,avail,?_,by omega,?_⟩
    · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ac
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact bc
        · exact clean _ (Finset.mem_of_mem_erase hw)
    · exact .binary diff (fun hh => fresh (avail hh)) (fun hh => fresh (sr hh))
        (clean v hv).1 (clean v hv).2 (replace ▸ flow)

end MonoTableTrim

namespace FullTable

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds
open MonoTableFlow
open TableFlowRoot (readBit foldBit)

def atom (i : Fin 12) : W := ![15408,983232,66060288,4227858432,270582939648,17317308137472,279241031760,558482063520,1116964193280,2233928386560,4467856773120,8935713546240] i

def raw : List W := List.ofFn atom
def location (x : Fin 36) : Nat :=
  if x.val = 0 then 4 else if x.val = 1 then 5 else if x.val = 6 then 6 else if x.val = 7 then 7 else 8+x.val
def left (x : Fin 36) : Fin 6 := ⟨(x.val/6) % 6,Nat.mod_lt _ (by decide)⟩
def right (x : Fin 36) : Fin 6 := ⟨x.val % 6,Nat.mod_lt _ (by decide)⟩
def value (x : Fin 36) := Nat.testBit 14708399466 x.val
def truth (i j : Fin 6) := Nat.testBit 14708399466 (6*i.val+j.val)
def fitsTable (t : W) := ∀ x : Fin 36, t.getLsbD (location x) = value x

set_option maxRecDepth 16384 in
theorem inputs : ∀ x : Fin 36, raw.map (fun w => w.getLsbD (location x)) = oneEach (left x) (right x) := by decide
theorem position : ∀ x : Fin 36, location x < 300 := by decide
theorem valueEq : ∀ x : Fin 36, truth (left x) (right x) = value x := by decide
theorem replay (C : Circuit) (hm : Mono C.gates) (h : Represents truth C) :
    fitsTable (result C.gates raw C.output) := by
  intro x
  rw [result,readBit,foldBit _ (allowed hm) _ _ (position x),inputs]
  exact (h (left x) (right x)).trans (valueEq x)

def necessaryId (i : Fin 4) : Fin 12 := ![2,4,6,10] i
def necessary : List W := List.ofFn (fun i : Fin 4 => atom (necessaryId i))
theorem necessaryRaw : necessary.toFinset ⊆ raw.toFinset := by decide

def pos (i : Fin 4) : Fin 36 := ![12,26,6,10] i
def negCell (i : Fin 4) : Fin 36 := ![0,2,7,7] i
set_option maxRecDepth 16384 in
theorem forced : ∀ i : Fin 4, value (pos i) = true ∧ value (negCell i) = false ∧
    ∀ j : Fin 12, (atom j).getLsbD (location (pos i)) = true →
      (atom j).getLsbD (location (negCell i)) = false → atom j = atom (necessaryId i) := by decide
theorem allUsed {p k t} (flow : Flow raw.toFinset p k 0 t) (sub : p ⊆ raw.toFinset)
    (cells : fitsTable t) : necessary.toFinset ⊆ p := by
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hw)
  obtain ⟨yes,no,only⟩ := forced i
  obtain ⟨v,hv,vp,vn⟩ := directed flow _ _ ((cells _).trans yes) ((cells _).trans no)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp (sub hv))
  exact (only j vp vn) ▸ hv

theorem clean {t : W} (cells : fitsTable t) : Clean t := by
  refine ⟨?_,?_⟩
  · rintro rfl
    have one : (0 : W).getLsbD 20 = true := cells (12 : Fin 36)
    exact Bool.false_ne_true (BitVec.getLsbD_zero.symm.trans one)
  · rintro rfl
    have zero : ones.getLsbD 4 = false := cells (0 : Fin 36)
    have one : ones.getLsbD 4 = true := by decide
    exact Bool.false_ne_true (one.symm.trans zero).symm

end FullTable



namespace Minor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds
open MonoTableTrim
open TableData (mkW)


def sample (n : Nat) : Fin 36 :=
  if n<150 then ![2,7,9,19,31,35] (⟨n % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6)
  else ![1,3,5,8,11,20,21,23,32,33] (⟨((n % 150) % 60)/6,by omega⟩ : Fin 10)

def select (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 300 =>
    w.getLsbD (FullTable.location (sample i.val)))).cast List.length_ofFn

theorem selectBit (w : W) (n : Nat) (h : n<300) : (select w).getLsbD n =
    w.getLsbD (FullTable.location (sample n)) := by
  simp only [select,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,h,↓reduceDIte,Option.getD_some]

theorem selectBin (o : Bool) (a b : W) : select (bin o a b) = bin o (select a) (select b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases o <;> simp [bin,selectBit _ _ hi]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem targetMap : ∀ i : Fin 300, FullTable.value (sample i.val) = target.getLsbD i.val := by decide
theorem outputMap {w : W} (f : FullTable.fitsTable w) : select w = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (selectBit _ i hi).trans ((f _).trans (targetMap ⟨i,hi⟩))


end Minor

namespace Minor


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds
open MonoTableTrim
open TableData (mkW)


def coreRaw : List W := [mkW 0 281473902968832 68719214592 16777153 4467856773185 4467856773185 4467856773185,
  mkW 4095 0 281406257233920 68702699526 26807140639110 26807140639110 26807140639110,
  mkW 0 262143 63 281406257233928 35742854185480 35742854185480 35742854185480,
  mkW 0 1073479680 262080 48 214457125112880 214457125112880 214457125112880,
  mkW 0 67645734912 16515072 4058 116164276102810 116164276102810 116164276102810,
  mkW 63 16515135 4329327038400 4330383998977 4467856773185 4467856773185 4467856773185,
  mkW 0 4330384003008 1057222656 277076930457604 17871427092740 17871427092740 17871427092740,
  mkW 4032 277076930457600 277144575934527 67662250016 142971416741920 142971416741920 142971416741920]
def lookup (w : W) : W := if w = FullTable.atom 0 then coreRaw.getD 0 0 else
  if w = FullTable.atom 1 then coreRaw.getD 1 0 else
  if w = FullTable.atom 3 then coreRaw.getD 2 0 else
  if w = FullTable.atom 5 then coreRaw.getD 3 0 else
  if w = FullTable.atom 7 then coreRaw.getD 4 0 else
  if w = FullTable.atom 8 then coreRaw.getD 5 0 else
  if w = FullTable.atom 9 then coreRaw.getD 6 0 else
  if w = FullTable.atom 11 then coreRaw.getD 7 0 else
  0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem inputData : ∀ j : Fin 12, ∀ i : Fin 300,
    (FullTable.atom j).getLsbD (FullTable.location (sample i.val)) =
    (lookup (FullTable.atom j)).getLsbD i.val := by decide
theorem inputMap {w : W} (h : w ∈ FullTable.raw.toFinset) : select w = lookup w := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (selectBit _ i hi).trans (inputData j ⟨i,hi⟩)

theorem deleted : dead select FullTable.necessary.toFinset = 4 := by
  have eq : FullTable.necessary.toFinset.filter (fun w => trivialWire (select w)) =
      FullTable.necessary.toFinset.filter (fun w => trivialWire (lookup w)) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun h => by rw [inputMap (FullTable.necessaryRaw h)])
  unfold dead
  rw [eq]
  decide

theorem projection : projected select FullTable.raw.toFinset =
    insert 0 (insert ones coreRaw.toFinset) := by
  unfold projected
  rw [Finset.image_congr (s:=FullTable.raw.toFinset) (g:=lookup) (fun _ h => inputMap h)]
  decide


end Minor

namespace Minor


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds
open MonoTableTrim
open TableData (mkW)


theorem restrictCircuit (C : Circuit) (mono : Monotone2 C) (rep : Represents FullTable.truth C) :
    ∃ (p : Finset W) (q : Nat), p ⊆ coreRaw.toFinset ∧ q+4 ≤ C.size ∧ Flow coreRaw.toFinset p q 0 target := by
  have hm : MonoTableFlow.Mono C.gates := by
    intro g hg; obtain ⟨op,ar⟩ := mono g hg; exact ⟨by simpa using op,ar⟩
  have cells := FullTable.replay C hm rep
  obtain ⟨p,k,sub,le,flow⟩ := MonoTableFlow.root C.gates C.output FullTable.raw hm (FullTable.clean cells)
  have start := FullTable.allUsed flow sub cells
  have finalWord := outputMap cells
  have nt : ¬trivialWire (select (result C.gates FullTable.raw C.output)) := by
    rw [finalWord]; unfold trivialWire; decide
  obtain ⟨m,bound,program⟩ := trim flow rfl select selectBin nt
  have charge : dead select FullTable.necessary.toFinset ≤ dead select p := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨mem,triv⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨start mem,triv⟩
  rw [deleted] at charge
  have larger : projected select p ⊆ projected select FullTable.raw.toFinset :=
    Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_mono select sub))
  have fullProgram := weaken program larger
  rw [projection,finalWord] at fullProgram
  let S := insert (0 : W) (insert ones coreRaw.toFinset)
  have input : coreRaw.toFinset ⊆ S := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  obtain ⟨P,q,ps,clean,small,short⟩ := normalize fullProgram coreRaw.toFinset input
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) TableData.nonconstant
  have only : P ⊆ coreRaw.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp (ps hx) with zero | rest
    · exact ((clean _ hx).1 zero).elim
    · exact (Finset.mem_insert.mp rest).resolve_left (clean _ hx).2
  change k ≤ C.size at le
  exact ⟨P,q,only,by omega,short⟩

end Minor

namespace FlowAsCircuit

open PEqualNP.CircuitLowerBounds
open TableFlow MonoTableFlow

theorem indexOfWord {w : W} {ws : List W} (h : w ∈ ws) : ∃ i, ws.getD i 0 = w := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i,by rw [List.getD_eq_getElem?_getD,hi]; rfl⟩

theorem realize {raw p k u t} (flow : Flow raw p k u t) (noNeg : u=0)
    (ws : List W) (sub : p ⊆ ws.toFinset) :
    ∃ C : Circuit, C.size = k ∧ Mono C.gates ∧ result C.gates ws C.output = t := by
  induction flow generalizing ws with
  | done w =>
    obtain ⟨i,hi⟩ := indexOfWord (List.mem_toFinset.mp (sub (Finset.mem_singleton_self w)))
    exact ⟨⟨[],i⟩,rfl,fun _ h => (List.not_mem_nil h).elim,hi⟩
  | unary => omega
  | @binary o a b r k u t diff fresh nr nz no tail ih =>
    obtain ⟨i,hi⟩ := indexOfWord (List.mem_toFinset.mp (sub (Finset.mem_insert_self ..)))
    obtain ⟨j,hj⟩ := indexOfWord (List.mem_toFinset.mp (sub (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
    let g : Gate := ⟨if o then .and else .or,[i,j]⟩
    have val : gate g ws = bin o a b := by
      cases o
      · change ws.getD i 0 ||| (ws.getD j 0 ||| 0) = a ||| b
        rw [hi,hj,orBot]
      · change ws.getD i 0 &&& (ws.getD j 0 &&& ones) = a &&& b
        rw [hi,hj,andTop]
    have tailSub : insert (bin o a b) r ⊆ (step ws g).toFinset := by
      intro x hx
      apply List.mem_toFinset.mpr
      rw [step,List.mem_append,val]
      rcases Finset.mem_insert.mp hx with rfl | hr
      · exact Or.inr (List.mem_singleton_self _)
      · exact Or.inl (List.mem_toFinset.mp (sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))))
    obtain ⟨C,sz,hmono,hval⟩ := ih noNeg (step ws g) tailSub
    refine ⟨⟨g::C.gates,C.output⟩,by simpa only [Circuit.size,List.length_cons] using congrArg Nat.succ sz,?_,hval⟩
    intro gate0 hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases o <;> simp [g]
    · exact hmono _ hg

end FlowAsCircuit

namespace Relabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open TableFlow TableFlowBounds
open Minor

def ordered : List W := [coreRaw.getD 5 0,coreRaw.getD 6 0,coreRaw.getD 7 0,coreRaw.getD 4 0,coreRaw.getD 0 0,coreRaw.getD 2 0,coreRaw.getD 1 0,coreRaw.getD 3 0]
def column (i j : Fin 4) : Nat := ![![0,180,168,198],![156,186,2,204],![162,192,174,5],![150,3,1,4]] i j
def known (i j : Fin 4) := Nat.testBit 6078 (4*i.val+j.val)

theorem rawSub : coreRaw.toFinset ⊆ ordered.toFinset := by decide
theorem data : ∀ i j : Fin 4, column i j < 300 ∧
    ordered.map (fun w => w.getLsbD (column i j)) = oneEach i j ∧
    target.getLsbD (column i j) = known i j := by decide

theorem represents {C : Circuit} (mono : MonoTableFlow.Mono C.gates)
    (val : result C.gates ordered C.output = target) : Represents known C := by
  intro i j
  obtain ⟨inside,rawEq,goalEq⟩ := data i j
  have eq := congrArg (fun w : W => w.getLsbD (column i j)) val
  change (result C.gates ordered C.output).getLsbD (column i j) = target.getLsbD (column i j) at eq
  rw [result,TableFlowRoot.readBit,TableFlowRoot.foldBit _ (MonoTableFlow.allowed mono) _ _ inside,rawEq,goalEq] at eq
  exact eq

theorem sizeFrom (h : ¬RepSizeAtMost known 10) {p q cost}
    (flow : Flow coreRaw.toFinset p q 0 target) (sub : p ⊆ coreRaw.toFinset)
    (bound : q+4 ≤ cost) : 15 ≤ cost := by
  obtain ⟨D,sz,good,val⟩ := FlowAsCircuit.realize flow rfl ordered (sub.trans rawSub)
  have ok : Monotone2 D := by
    intro g hg
    obtain ⟨op,ar⟩ := good g hg
    exact ⟨by simpa using op,ar⟩
  have correct := represents good val
  by_contra! tooSmall
  apply h
  exact ⟨D,ok,by omega,correct⟩


end Relabel



namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuit : Circuit := ⟨[⟨.or,[0,6]⟩, ⟨.or,[1,9]⟩, ⟨.or,[2,7]⟩, ⟨.or,[3,4]⟩, ⟨.or,[5,11]⟩, ⟨.or,[8,12]⟩, ⟨.or,[10,16]⟩, ⟨.or,[16,13]⟩, ⟨.or,[8,19]⟩, ⟨.and,[15,20]⟩, ⟨.and,[18,13]⟩, ⟨.or,[17,22]⟩, ⟨.or,[14,19]⟩, ⟨.and,[24,23]⟩, ⟨.or,[21,25]⟩],26⟩
theorem mono : Monotone2 circuit := by
  intro g hg
  simp only [circuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem before : NestedCover.ReadsBack 12 circuit := by
  intro j hj
  exact (by decide : ∀ a : Fin 15, ∀ i ∈ (NestedCover.gateAt circuit a.val).inputs, i < 12+a.val) ⟨j,hj⟩
end Witness

open Witness in
theorem upper :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C
 := ⟨circuit,mono,before,by decide,by decide⟩

end PEqualNP.Outside.V_meta_124468__k15

open PEqualNP.Outside.V_meta_124468__k15 in
theorem PEqualNP.Outside.V_meta_124468__k15 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨upper,?_⟩
  intro C hm _ hc
  obtain ⟨p,q,sub,bound,flow⟩ := Minor.restrictCircuit C hm hc
  apply Relabel.sizeFrom _ flow sub bound
  exact PriorCore
