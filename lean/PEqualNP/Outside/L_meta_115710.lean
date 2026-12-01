import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115710
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Names := Finset ℕ

def Pull (S T A : Names) (j : ℕ) : Names :=
  S.erase j ∪ (if j ∈ T then A else ∅)

def Budget (k : ℕ) (P N : Names) : Prop :=
  (N = ∅ ∧ P.card ≤ k+1) ∨ P.card + N.card ≤ k ∨ (P ∪ N).card + 1 ≤ k

theorem pullBound (S T A : Names) (j : ℕ) :
    (Pull S T A j).card + (if j ∈ S then 1 else 0) ≤
      S.card + (if j ∈ T then A.card else 0) := by
  have h := Finset.card_union_le (S.erase j) (if j ∈ T then A else ∅)
  have he : (S.erase j).card + (if j ∈ S then 1 else 0) = S.card := by
    by_cases hs : j ∈ S
    · simpa [hs] using Finset.card_erase_add_one hs
    · simp [hs]
  have ht : (if j ∈ T then A else ∅).card = (if j ∈ T then A.card else 0) := by
    split_ifs <;> simp
  rw [ht] at h
  change (S.erase j ∪ _).card + _ ≤ _
  omega

theorem pullUnion (P N A : Names) (j : ℕ) (b : Bool) :
    Pull P (if b then N else P) A j ∪ Pull N (if b then P else N) A j =
      Pull (P ∪ N) (P ∪ N) A j := by
  ext x
  cases b <;> by_cases hp : j ∈ P <;> by_cases hn : j ∈ N <;>
    by_cases hx : x = j <;> simp_all [Pull] <;> tauto

theorem advance (P N A : Names) (j k : ℕ) (b : Bool)
    (hsize : A.card ≤ (if b then 1 else 2))
    (h : Budget k P N) :
    Budget (k+1) (Pull P (if b then N else P) A j) (Pull N (if b then P else N) A j) := by
  have hp := pullBound P (if b then N else P) A j
  have hn := pullBound N (if b then P else N) A j
  have hu := pullBound (P ∪ N) (P ∪ N) A j
  rw [← pullUnion P N A j b] at hu
  have overlap := Finset.card_union_add_card_inter P N
  have hempty (hb : b = false) (he : N = ∅) : Pull N (if b then P else N) A j = ∅ := by
    simp [Pull,hb,he]
  unfold Budget at h ⊢
  rcases h with ⟨he,h1⟩ | h2 | h3
  · cases b
    · left
      refine ⟨hempty rfl he, ?_⟩
      by_cases hP : j ∈ P <;> simp [hP] at hp hsize ⊢ <;> omega
    · right; left
      subst N
      by_cases hP : j ∈ P <;> simp [Pull,hP,Finset.card_erase_of_mem] at hsize ⊢ <;> omega
  · right
    by_cases hP : j ∈ P <;> by_cases hN : j ∈ N
    · right
      have hi : 0 < (P ∩ N).card := Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨hP,hN⟩⟩
      cases b <;> simp [hP,hN] at hu hsize ⊢ <;> omega
    all_goals
      left
      cases b <;> simp [hP,hN] at hp hn hsize ⊢ <;> omega
  · right; right
    by_cases hj : j ∈ P ∪ N <;> cases b <;> simp only [hj,Bool.false_eq_true,↓reduceIte] at hu hsize ⊢ <;> omega


def OpOK (g : Gate) := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def neg (g : Gate) : Bool := match g.op with | .not => true | _ => false
def args (g : Gate) : Names :=
  if neg g then (g.inputs.take 1).toFinset else g.inputs.toFinset
def readBit (x : List Bool) (i : ℕ) := x.getD i false
def val (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map (readBit x))
def step (x : List Bool) (g : Gate) := x ++ [val g x]
def LeOn (S : Names) (x y : List Bool) := ∀ i ∈ S, readBit x i = true → readBit y i = true

theorem arguments (g : Gate) (h : OpOK g) : (args g).card ≤ (if neg g then 1 else 2) := by
  cases hh : neg g
  · simpa [args,hh] using (List.toFinset_card_le g.inputs).trans h.2
  · simpa [args,hh] using (List.toFinset_card_le (g.inputs.take 1)).trans
      (show (g.inputs.take 1).length ≤ 1 by simp)

theorem gateLe (g : Gate) (hg : OpOK g) (x y : List Bool)
    (h : if neg g then LeOn (args g) y x else LeOn (args g) x y) :
    val g x = true → val g y = true := by
  obtain ⟨op,ins⟩ := g
  rcases hg.1 with he | he | he <;> change op = _ at he <;> subst op
  · simp [neg,args,LeOn] at h
    simpa [val,GateOp.eval] using fun (hx : ∀ i ∈ ins, readBit x i = true) i hi => h i hi (hx i hi)
  · simp [neg,args,LeOn] at h
    simp [val,GateOp.eval]
    intro i hi hx
    exact ⟨i,hi,h i hi hx⟩
  · cases ins with
    | nil => simp [val,GateOp.eval]
    | cons i l =>
      simp [neg,args,LeOn] at h
      simp [val,GateOp.eval]
      cases hx : readBit x i <;> cases hy : readBit y i <;> simp_all

theorem readAppend (x : List Bool) (z : Bool) (i : ℕ) :
    readBit (x ++ [z]) i = if i = x.length then z else readBit x i := by
  unfold readBit
  by_cases hi : i < x.length
  · simp only [(show i ≠ x.length by omega), ↓reduceIte,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
  · by_cases he : i = x.length
    · subst i; simp [List.getD_eq_getElem?_getD]
    · simp [List.getD_eq_getElem?_getD,he,List.getElem?_eq_none (by omega : x.length ≤ i),
        List.getElem?_eq_none (by simp; omega : (x ++ [z]).length ≤ i)]

theorem pulled (S T A : Names) {i j : ℕ} (hi : i ∈ S) (hne : i ≠ j) : i ∈ Pull S T A j :=
  Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hi⟩)

theorem active (S T A : Names) {j : ℕ} (hj : j ∈ T) : A ⊆ Pull S T A j := by
  intro i hi; exact Finset.mem_union_right _ (by simpa [hj] using hi)

theorem liftLe (g : Gate) (hg : OpOK g) (P N : Names) {x y : List Bool} {j : ℕ}
    (hx : x.length = j) (hy : y.length = j)
    (hp : LeOn (Pull P (if neg g then N else P) (args g) j) x y)
    (hn : LeOn (Pull N (if neg g then P else N) (args g) j) y x) :
    LeOn P (step x g) (step y g) := by
  intro i hi
  simp only [step,readAppend,hx,hy]
  split_ifs with he
  · subst i; apply gateLe g hg
    cases hneg : neg g <;> simp only [hneg,↓reduceIte] at hp hn ⊢
    · exact fun a ha => hp a (active _ _ _ hi ha)
    · exact fun a ha => hn a (active _ _ _ hi ha)
  · exact hp i (pulled _ _ _ hi he)

theorem trace (gs : List Gate) (good : ∀ g ∈ gs, OpOK g) (j k : ℕ) (P N : Names)
    (hb : Budget k P N) :
    ∃ U V : Names, Budget (k+gs.length) U V ∧
      ∀ x y : List Bool, x.length = j → y.length = j → LeOn U x y → LeOn V y x →
        LeOn P (gs.foldl step x) (gs.foldl step y) ∧ LeOn N (gs.foldl step y) (gs.foldl step x) := by
  induction gs generalizing j k P N with
  | nil => exact ⟨P,N,by simpa using hb,fun _ _ _ _ hp hn => ⟨hp,hn⟩⟩
  | cons g gs ih =>
    obtain ⟨S,T,hst,hh⟩ := ih (fun a ha => good a (by simp [ha])) (j+1) k P N hb
    have hg := good g (by simp)
    refine ⟨Pull S (if neg g then T else S) (args g) j, Pull T (if neg g then S else T) (args g) j, ?_,?_⟩
    · have h := advance S T (args g) j (k+gs.length) (neg g) (arguments g hg) hst
      simpa [Nat.add_assoc] using h
    · intro x y hx hy hp hn
      exact hh _ _ (by simp [step,hx]) (by simp [step,hy])
        (liftLe g hg S T hx hy hp hn) (liftLe g hg T S hy hx hn hp)


def rise (x y : List Bool) : Names :=
  (Finset.range x.length).filter fun i => readBit x i && !readBit y i

theorem leOfRise {S : Names} {x y : List Bool} (h : ∀ i ∈ rise x y, i ∉ S) :
    LeOn S x y := by
  intro i hi hx
  by_contra hy
  have hlt : i < x.length := by
    by_contra! hl
    simp [readBit, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at hx
  have hm : i ∈ rise x y := by
    simp [rise, hlt, hx, Bool.eq_false_iff.mpr hy]
  exact h i hm hi

def sample (i j : Fin 6) : List Bool :=
  List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)

def edge (mask : ℕ) (i j : Fin 6) : Bool :=
  mask.testBit (6 * min i.val j.val + max i.val j.val)

def Guarded (mask : ℕ) (P N : Names) : Prop :=
  ∀ i j i' j' : Fin 6,
    LeOn P (sample i j) (sample i' j') →
    LeOn N (sample i' j') (sample i j) →
    edge mask i j = true → edge mask i' j' = true

theorem positive {mask : ℕ} {P N : Names} (h : Guarded mask P N)
    (a : ℕ) (i j i' j' : Fin 6)
    (d : edge mask i j = true ∧ edge mask i' j' = false ∧
      rise (sample i j) (sample i' j') = {a} ∧ rise (sample i' j') (sample i j) = ∅) :
    a ∈ P := by
  by_contra ha
  have flip := h i j i' j'
    (leOfRise (by simp [d.2.2.1, ha])) (leOfRise (by simp [d.2.2.2])) d.1
  rw [d.2.1] at flip
  contradiction

theorem negative {mask : ℕ} {P N : Names} (h : Guarded mask P N)
    (a : ℕ) (i j i' j' : Fin 6)
    (d : edge mask i j = true ∧ edge mask i' j' = false ∧
      rise (sample i j) (sample i' j') = ∅ ∧ rise (sample i' j') (sample i j) = {a}) :
    a ∈ N := by
  by_contra ha
  have flip := h i j i' j'
    (leOfRise (by simp [d.2.2.1])) (leOfRise (by simp [d.2.2.2, ha])) d.1
  rw [d.2.1] at flip
  contradiction

theorem bounded {mask : ℕ} {C : Circuit} (hf : FanInTwo C)
    (hr : ∀ i j : Fin 6, C.eval (sample i j) = edge mask i j) :
    ∃ P N : Names, Budget C.size P N ∧ Guarded mask P N := by
  have hg : ∀ g ∈ C.gates, OpOK g := by
    intro g h
    obtain ⟨hop, hl⟩ := hf g h
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hop, hl⟩
  have hb : Budget 0 {C.output} ∅ := Or.inl ⟨rfl, by simp⟩
  obtain ⟨P, N, b, h⟩ := trace C.gates hg 6 0 _ _ hb
  refine ⟨P, N, by simpa [Circuit.size] using b, ?_⟩
  intro i j i' j' hp hn ht
  have e := (h (sample i j) (sample i' j') (by simp [sample]) (by simp [sample]) hp hn).1
    C.output (Finset.mem_singleton_self _)
  rw [← hr i j] at ht
  rw [← hr i' j']
  exact e ht

theorem floorSize (C : Circuit) (hf : FanInTwo C)
    (hr : ∀ i j : Fin 6, C.eval (sample i j) = edge 20287 i j) : 6 < C.size := by
  obtain ⟨P, N, hb, hg⟩ := bounded hf hr
  have p0 := positive hg 0 0 1 1 1 (by decide)
  have p1 := positive hg 1 1 3 3 3 (by decide)
  have p2 := positive hg 2 1 2 1 1 (by decide)
  have p3 := positive hg 3 1 3 1 1 (by decide)
  have p4 := positive hg 4 1 4 1 1 (by decide)
  have p5 := positive hg 5 1 5 1 1 (by decide)
  have n3 := negative hg 3 2 2 2 3 (by decide)
  have n4 := negative hg 4 2 2 2 4 (by decide)
  have n5 := negative hg 5 2 2 2 5 (by decide)
  have hp : 6 ≤ (P).card := by
    have sub : ({0, 1, 2, 3, 4, 5} : Names) ⊆ P := by
      simp [Finset.insert_subset_iff, p0, p1, p2, p3, p4, p5]
    calc 6 = ({0, 1, 2, 3, 4, 5} : Names).card := by decide
         _ ≤ _ := Finset.card_le_card sub
  have hn : 3 ≤ (N).card := by
    have sub : ({3, 4, 5} : Names) ⊆ N := by
      simp [Finset.insert_subset_iff, n3, n4, n5]
    calc 3 = ({3, 4, 5} : Names).card := by decide
         _ ≤ _ := Finset.card_le_card sub
  have hu : 6 ≤ (P ∪ N).card := by
    have sub : ({0, 1, 2, 3, 4, 5} : Names) ⊆ P ∪ N := by
      simp [Finset.insert_subset_iff, p0, p1, p2, p3, p4, p5]
    calc 6 = ({0, 1, 2, 3, 4, 5} : Names).card := by decide
         _ ≤ _ := Finset.card_le_card sub
  rcases hb with ⟨he, _⟩ | h | h
  · simp [he] at n3
  · omega
  · omega

end PEqualNP.Outside.L_meta_115710

theorem PEqualNP.Outside.L_meta_115710 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (20287 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hf, hs, hr⟩
  exact (Nat.not_lt_of_ge hs) (PEqualNP.Outside.L_meta_115710.floorSize C hf hr)
