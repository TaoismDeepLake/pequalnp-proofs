import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_118935

namespace FreeGateElim


abbrev Fn (α : Type) := α → Bool
abbrev K {α : Type} (c : Bool) : Fn α := fun _ => c
abbrev N {α : Type} (a : Fn α) : Fn α := fun x => !a x
abbrev A {α : Type} (a b : Fn α) : Fn α := fun x => a x && b x
abbrev liftF {α β : Type} (r : β → α) (f : Fn α) : Fn β := fun x => f (r x)
def more {α : Type} (S : Fn α → Prop) (g t : Fn α) : Prop := S t ∨ t = g ∨ t = N g

inductive Build {α : Type} : (Fn α → Prop) → Nat → Fn α → Prop where
  | done {S t} (ht : S t) : Build S 0 t
  | step {S t u v k} (hu : S u) (hv : S v) (tail : Build (more S (A u v)) k t) :
      Build S (k+1) t

structure Closed {α : Type} (S : Fn α → Prop) : Prop where
  const : ∀ b, S (K b)
  neg : ∀ t, S t → S (N t)

theorem closedMore {α : Type} {S : Fn α → Prop} (good : Closed S) (g : Fn α) :
    Closed (more S g) := by
  refine ⟨fun b => Or.inl (good.const b), ?_⟩
  intro t ht
  rcases ht with ht | rfl | rfl
  · exact Or.inl (good.neg _ ht)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by funext x; simp))

theorem mapsMore {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop} {r : β → α}
    (map : ∀ t, S t → T (liftF r t)) (g : Fn α) :
    ∀ t, more S g t → more T (liftF r g) (liftF r t) := by
  intro t ht
  rcases ht with h | rfl | rfl
  · exact Or.inl (map _ h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem mapsFold {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop} {r : β → α}
    (good : Closed T) (map : ∀ t, S t → T (liftF r t)) {g : Fn α} (hg : T (liftF r g)) :
    ∀ t, more S g t → T (liftF r t) := by
  intro t ht
  rcases ht with h | rfl | rfl
  · exact map _ h
  · exact hg
  · exact good.neg _ hg

theorem mapBuild {α β : Type} (r : β → α) {S : Fn α → Prop} {T : Fn β → Prop}
    {k t} (h : Build S k t) (map : ∀ f, S f → T (liftF r f)) : Build T k (liftF r t) := by
  induction h generalizing T with
  | done h => exact .done (map _ h)
  | step hu hv _ ih => exact .step (map _ hu) (map _ hv) (ih (mapsMore map _))

theorem constLeft {α : Type} {T : Fn α → Prop} (good : Closed T) {u v : Fn α}
    (h : ∃ b, u = K b) (hv : T v) : T (A u v) := by
  obtain ⟨b,rfl⟩ := h
  cases b
  · exact good.const false
  · exact hv

theorem constRight {α : Type} {T : Fn α → Prop} (good : Closed T) {u v : Fn α}
    (h : ∃ b, v = K b) (hu : T u) : T (A u v) := by
  have e : A u v = A v u := funext fun x => Bool.and_comm _ _
  rw [e]
  exact constLeft good h hu

theorem saveOne {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop}
    (r : β → α) (I : Fn α → Prop) (iand : ∀ u v, I u → I v → I (A u v))
    (ineg : ∀ u, I u → I (N u)) {k t} (h : Build S k t)
    (good : Closed T) (map : ∀ f, S f → T (liftF r f))
    (shape : ∀ f, S f → I f ∨ ∃ b, liftF r f = K b)
    (depends : ¬ I t) (nc : ∀ b, liftF r t ≠ K b) :
    ∃ q, q+1 ≤ k ∧ Build T q (liftF r t) := by
  classical
  induction h generalizing T with
  | done ht =>
    rcases shape _ ht with indep | ⟨b,eq⟩
    · exact (depends indep).elim
    · exact (nc _ eq).elim
  | @step S t u v k hu hv tail ih =>
    by_cases iu : I u
    · by_cases iv : I v
      · have ig := iand _ _ iu iv
        have next : ∀ f, more S (A u v) f → I f ∨ ∃ b, liftF r f = K b := by
          intro f hf
          rcases hf with hf | rfl | rfl
          · exact shape _ hf
          · exact Or.inl ig
          · exact Or.inl (ineg _ ig)
        obtain ⟨q,hq,hbuild⟩ := ih (closedMore good _) (mapsMore map _) next depends nc
        exact ⟨q+1,by omega,.step (map _ hu) (map _ hv) hbuild⟩
      · have hc := (shape v hv).resolve_left iv
        exact ⟨k,le_rfl,mapBuild r tail (mapsFold good map (constRight good hc (map _ hu)))⟩
    · have hc := (shape u hu).resolve_left iu
      exact ⟨k,le_rfl,mapBuild r tail (mapsFold good map (constLeft good hc (map _ hv)))⟩

def atom {α β : Type} (r : Bool → β → α) (f : Fn α) : Prop :=
  (∃ b, liftF (r b) f = K false) ∧ ∀ b, ∃ c, liftF (r b) f = K c

theorem saveTwo {α β : Type} {S : Fn α → Prop} (T : Bool → Fn β → Prop)
    (r : Bool → β → α) (I : Fn α → Prop) (iand : ∀ u v, I u → I v → I (A u v))
    (ineg : ∀ u, I u → I (N u)) {k t} (h : Build S k t)
    (good : ∀ b, Closed (T b)) (map : ∀ b f, S f → T b (liftF (r b) f))
    (shape : ∀ f, S f → I f ∨ atom r f)
    (depends : ¬ I t) (nc : ∀ b c, liftF (r b) t ≠ K c) :
    ∃ b q, q+2 ≤ k ∧ Build (T b) q (liftF (r b) t) := by
  classical
  induction h generalizing T with
  | done ht =>
    rcases shape _ ht with indep | ha
    · exact (depends indep).elim
    · obtain ⟨c,hc⟩ := ha.2 false
      exact (nc _ _ hc).elim
  | @step S t u v k hu hv tail ih =>
    by_cases both : I u ∧ I v
    · have ig := iand _ _ both.1 both.2
      have next : ∀ f, more S (A u v) f → I f ∨ atom r f := by
        intro f hf
        rcases hf with hf | rfl | rfl
        · exact shape _ hf
        · exact Or.inl ig
        · exact Or.inl (ineg _ ig)
      obtain ⟨b,q,hq,bb⟩ := ih (fun b => more (T b) (liftF (r b) (A u v)))
        (fun b => closedMore (good b) _) (fun b => mapsMore (map b) _) next depends nc
      exact ⟨b,q+1,by omega,.step (map b _ hu) (map b _ hv) bb⟩
    · have kz : ∃ b, liftF (r b) (A u v) = K false := by
        by_cases iu : I u
        · have iv : ¬ I v := fun hv' => both ⟨iu,hv'⟩
          obtain ⟨b,hb⟩ := ((shape _ hv).resolve_left iv).1
          refine ⟨b, funext fun x => ?_⟩
          have ex := congrFun hb x
          change v (r b x) = false at ex
          simp [liftF,A,K,ex]
        · obtain ⟨b,hb⟩ := ((shape _ hu).resolve_left iu).1
          refine ⟨b, funext fun x => ?_⟩
          have ex := congrFun hb x
          change u (r b x) = false at ex
          simp [liftF,A,K,ex]
      obtain ⟨b,hzero⟩ := kz
      have next : ∀ f, more S (A u v) f → I f ∨ ∃ c, liftF (r b) f = K c := by
        intro f hf
        rcases hf with h0 | rfl | rfl
        · exact (shape f h0).imp_right (fun h0 => h0.2 b)
        · exact Or.inr ⟨false,hzero⟩
        · exact Or.inr ⟨true,congrArg N hzero⟩
      have hg : T b (liftF (r b) (A u v)) := hzero ▸ (good b).const false
      obtain ⟨q,hq,hbuild⟩ := saveOne (r b) I iand ineg tail (good b)
        (mapsFold (good b) (map b) hg) next depends (nc b)
      exact ⟨b,q,by omega,hbuild⟩


end FreeGateElim

namespace FreeGateInputs


open PEqualNP.Outside.L_meta_118935.FreeGateElim

abbrev Input (n : Nat) := Fin n → Bool
def lit {n} (i : Fin n) (s : Bool) (x : Input n) := if s then !(x i) else x i
def Base (n : Nat) (f : Fn (Input n)) : Prop := (∃ b, f = K b) ∨ ∃ i s, f = lit i s
theorem baseClosed (n : Nat) : Closed (Base n) := by
  refine ⟨fun b => Or.inl ⟨b,rfl⟩, ?_⟩
  intro f h
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨!b,rfl⟩
  · exact Or.inr ⟨i,!s,by funext x; cases s <;> simp [lit,N]⟩

abbrev put {n} (p : Fin n) (b : Bool) (x : Input n) := Function.update x p b
def indep {n} (p : Fin n) (f : Fn (Input n)) := ∀ x, f (put p false x) = f (put p true x)

theorem indepA {n} (p : Fin n) (u v : Fn (Input n)) (hu : indep p u) (hv : indep p v) :
    indep p (A u v) := fun x => congrArg₂ (· && ·) (hu x) (hv x)
theorem indepN {n} (p : Fin n) (u : Fn (Input n)) (hu : indep p u) : indep p (N u) :=
  fun x => congrArg (fun b => !b) (hu x)

theorem shapes {n} (p : Fin n) (f : Fn (Input n)) (hf : Base n f) :
    indep p f ∨ atom (put p) f := by
  rcases hf with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl (fun _ => rfl)
  · by_cases h : i = p
    · subst i
      right
      refine ⟨⟨s,?_⟩,fun b => ⟨if s then !b else b,?_⟩⟩
      · funext x; cases s <;> simp [liftF,lit,put,K]
      · funext x; cases s <;> simp [liftF,lit,put,K]
    · left
      intro x
      simp [lit,put,h]

theorem pinBase {n} (p : Fin n) (b) (f : Fn (Input n)) (hf : Base n f) :
    Base n (liftF (put p b) f) := by
  rcases hf with ⟨c,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨c,rfl⟩
  · by_cases h : i = p
    · subst i
      exact Or.inl ⟨if s then !b else b,by funext x; simp [liftF,lit,put,K]⟩
    · exact Or.inr ⟨i,s,by funext x; simp [liftF,lit,put,h]⟩

theorem keepOne {n k} {t : Fn (Input n)} (p : Fin n) (b : Bool) (h : Build (Base n) k t)
    (w : Input n) (hw : t (put p false w) ≠ t (put p true w))
    (x y : Input n) (hnc : t (put p b x) ≠ t (put p b y)) :
    ∃ q, q+1 ≤ k ∧ Build (Base n) q (liftF (put p b) t) := by
  apply saveOne (put p b) (indep p) (indepA p) (indepN p) h (baseClosed n) (pinBase p b)
  · exact fun f hf => (shapes p f hf).imp_right (fun a => a.2 b)
  · exact fun hi => hw (hi w)
  · intro c eq
    exact hnc ((congrFun eq x).trans (congrFun eq y).symm)

theorem keepTwo {n k} {t : Fn (Input n)} (p : Fin n) (h : Build (Base n) k t)
    (w : Input n) (hw : t (put p false w) ≠ t (put p true w))
    (x y : Input n) (hnc : ∀ b, t (put p b x) ≠ t (put p b y)) :
    ∃ b q, q+2 ≤ k ∧ Build (Base n) q (liftF (put p b) t) := by
  apply saveTwo (fun _ => Base n) (put p) (indep p) (indepA p) (indepN p) h
    (fun _ => baseClosed n) (pinBase p) (shapes p)
  · exact fun hi => hw (hi w)
  · intro b c eq
    exact hnc b ((congrFun eq x).trans (congrFun eq y).symm)


end FreeGateInputs

namespace FreeGateCircuit


open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_118935.FreeGateElim PEqualNP.Outside.L_meta_118935.FreeGateInputs

def Allowed (gs : List Gate) := ∀ g ∈ gs,
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2
def wt (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1
def count (gs : List Gate) : Nat := (gs.map wt).sum
theorem wt_le (g : Gate) : wt g ≤ 1 := by cases g with | mk op ins => cases op <;> simp [wt]
theorem cnt_le (gs : List Gate) : count gs ≤ gs.length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    have := wt_le g
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem cnt_lt {gs : List Gate} (hn : ∃ g ∈ gs, g.op = GateOp.not) : count gs+1 ≤ gs.length := by
  induction gs with
  | nil => simp at hn
  | cons g gs ih =>
    obtain ⟨u,hu,eu⟩ := hn
    rcases List.mem_cons.mp hu with rfl | hu
    · have he : wt u = 0 := by simp [wt,eu]
      simpa [count,he] using cnt_le gs
    · have := ih ⟨u,hu,eu⟩
      have := wt_le g
      simp only [count,List.map_cons,List.sum_cons,List.length_cons] at *
      omega

def wire {α : Type} (w : List (Fn α)) (i : Nat) : Fn α := w[i]?.getD (K false)
def gateVal {α : Type} (g : Gate) (w : List (Fn α)) (x : α) : Bool :=
  g.op.eval (g.inputs.map fun i => wire w i x)
def grow {α : Type} (w : List (Fn α)) (g : Gate) := w ++ [gateVal g w]
def result {α : Type} (gs : List Gate) (w : List (Fn α)) (o : Nat) := wire (gs.foldl grow w) o

theorem avail {α : Type} {S : Fn α → Prop} {w : List (Fn α)} (good : Closed S)
    (hw : ∀ f ∈ w, S f) (i : Nat) : S (wire w i) := by
  unfold wire
  cases h : w[i]? with
  | none => exact good.const false
  | some v =>
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
    exact hw _ (e ▸ List.getElem_mem hi)

theorem gateChoice {α : Type} {S : Fn α → Prop} (good : Closed S)
    (w : List (Fn α)) (hw : ∀ f ∈ w, S f) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    S (gateVal g w) ∨ (wt g = 1 ∧ ∃ a b, S a ∧ S b ∧ more S (A a b) (gateVal g w)) := by
  have src := avail good hw
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,le⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at ops
  change args.length ≤ 2 at le
  rcases ops with rfl | rfl | rfl
  · cases args with
    | nil => exact Or.inl (good.const true)
    | cons i rest =>
      cases rest with
      | nil =>
        left
        convert src i using 1
        funext x; simp [gateVal,GateOp.eval]
      | cons j tail =>
        cases tail with
        | nil =>
          right
          refine ⟨rfl,wire w i,wire w j,src i,src j,Or.inr (Or.inl ?_)⟩
          funext x; simp [gateVal,GateOp.eval,A]
        | cons j ts => simp at le
  · cases args with
    | nil => exact Or.inl (good.const false)
    | cons i rest =>
      cases rest with
      | nil =>
        left
        convert src i using 1
        funext x; simp [gateVal,GateOp.eval]
      | cons j tail =>
        cases tail with
        | nil =>
          right
          refine ⟨rfl,N (wire w i),N (wire w j),good.neg _ (src i),good.neg _ (src j),
            Or.inr (Or.inr ?_)⟩
          funext x; simp [gateVal,GateOp.eval,N,A]
        | cons j ts => simp at le
  · cases args with
    | nil => exact Or.inl (good.const true)
    | cons i is => exact Or.inl (good.neg _ (src i))

theorem convertGates {α : Type} (gs : List Gate) (o : Nat) (ok : Allowed gs)
    (w : List (Fn α)) (S : Fn α → Prop) (good : Closed S) (hw : ∀ f ∈ w, S f) :
    ∃ k, k ≤ count gs ∧ Build S k (result gs w o) := by
  induction gs generalizing w S with
  | nil => exact ⟨0,le_rfl,.done (avail good hw o)⟩
  | cons g gs ih =>
    have tail : Allowed gs := fun f hf => ok f (List.mem_cons_of_mem _ hf)
    have hg := gateChoice good w hw g (ok _ (List.mem_cons_self ..))
    rcases hg with keep | ⟨weight,a,b,ha,hb,inc⟩
    · have hw' : ∀ f ∈ grow w g, S f := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact hw _ h
        · exact (List.mem_singleton.mp h) ▸ keep
      obtain ⟨k,hk,hh⟩ := ih tail (grow w g) S good hw'
      refine ⟨k,?_,hh⟩
      simpa only [count,List.map_cons,List.sum_cons] using hk.trans (Nat.le_add_left _ (wt g))
    · have hw' : ∀ f ∈ grow w g, more S (A a b) f := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact Or.inl (hw _ h)
        · exact (List.mem_singleton.mp h) ▸ inc
      obtain ⟨k,hk,hh⟩ := ih tail (grow w g) _ (closedMore good _) hw'
      refine ⟨k+1,?_,.step ha hb hh⟩
      simp only [count,List.map_cons,List.sum_cons,weight] at *
      omega

theorem readMap {α : Type} (w : List (Fn α)) (i : Nat) (x : α) :
    (w.map fun f => f x).getD i false = wire w i x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,wire]
  cases w[i]? <;> rfl

theorem evalFold {α : Type} (gs : List Gate) (w : List (Fn α)) (x : α) :
    (gs.foldl grow w).map (fun f => f x) =
      gs.foldl (fun q g => q ++ [g.op.eval (g.inputs.map fun i => q.getD i false)])
        (w.map fun f => f x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih,grow,List.map_append,List.map_cons,List.map_nil,gateVal,readMap]

theorem root (n : Nat) (gs : List Gate) (o : Nat) (ok : Allowed gs) :
    ∃ k, k ≤ count gs ∧ Build (Base n) k (fun x : Input n => Circuit.eval ⟨gs,o⟩ (List.ofFn x)) := by
  let ws : List (Fn (Input n)) := List.ofFn (fun i : Fin n => fun x : Input n => x i)
  have hw : ∀ f ∈ ws, Base n f := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact Or.inr ⟨i,false,rfl⟩
  obtain ⟨k,hk,build⟩ := convertGates gs o ok ws (Base n) (baseClosed n) hw
  refine ⟨k,hk,?_⟩
  convert build using 1
  funext x
  change (gs.foldl _ (List.ofFn x)).getD o false = wire (gs.foldl grow ws) o x
  rw [← readMap,evalFold]
  have e : ws.map (fun f => f x) = List.ofFn x := by simp [ws,List.map_ofFn,Function.comp_def]
  rw [e]


end FreeGateCircuit

namespace SignedWordPool


open PEqualNP.Outside.L_meta_118935.FreeGateElim

abbrev W := BitVec 32
abbrev Row := Fin 32
def val (w : W) (r : Row) := w.getLsbD r.val
def pool (p : List W) (f : Fn Row) := ∃ w ∈ p, f = val w
def lower (p : List W) (t : W) (d : Nat) := ∀ k, Build (pool p) k (val t) → d ≤ k

theorem nand (a b : W) : A (val a) (val b) = val (a &&& b) := by
  funext r
  simp [A,val]
theorem invert (a : W) : N (val a) = val (~~~a) := by
  funext r
  simp [N,val,r.isLt]
theorem valInj {a b : W} (e : val a = val b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  exact congrFun e ⟨r,hr⟩
def kw (b : Bool) : W := if b then 4294967295 else 0
theorem valK (b) : val (kw b) = K b := by
  funext r
  cases b
  · exact (by decide : ∀ j : Row, val (kw false) j = false) r
  · exact (by decide : ∀ j : Row, val (kw true) j = true) r
def fullPool (p : List W) : Prop :=
  0 ∈ p ∧ (4294967295 : W) ∈ p ∧ ∀ w ∈ p, (~~~w) ∈ p
instance (p : List W) : Decidable (fullPool p) :=
  decidable_of_iff ((p.contains 0 && (p.contains 4294967295 && p.all (fun w => p.contains (~~~w)))) = true)
    (by simp only [fullPool,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true])
theorem closed {p : List W} (h : fullPool p) : Closed (pool p) := by
  constructor
  · intro b
    refine ⟨kw b,?_,(valK b).symm⟩
    cases b
    · exact h.1
    · exact h.2.1
  · rintro f ⟨w,hw,rfl⟩
    exact ⟨~~~w,h.2.2 w hw,invert w⟩
theorem negBuild {S : Fn Row → Prop} {k f} (h : Build S k f) (hc : Closed S) :
    Build S k (N f) := by
  induction h with
  | done h => exact .done (hc.neg _ h)
  | step hu hv _ ih => exact .step hu hv (ih (closedMore hc _))

def pos (i : Nat) (b : Bool) (r : Row) : Row :=
  ⟨(r.val % 2^i + b.toNat * 2^i + (r.val / 2^i) * 2^(i+1)) % 32, Nat.mod_lt _ (by decide)⟩
def changeRows (r : Row → Row) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Row => val w (r j))).cast (by simp)
def pw (i : Nat) (b : Bool) (w : W) : W := changeRows (pos i b) w
theorem valChange (r : Row → Row) (w : W) : liftF r (val w) = val (changeRows r w) := by
  funext j
  let bs := List.ofFn fun z : Row => val w (r z)
  have len : bs.length = 32 := by simp [bs]
  change val w (r j) = ((BitVec.ofBoolListLE bs).cast len).getLsbD j.val
  calc
    _ = bs.getD j.val false := by fin_cases j <;> rfl
    _ = (BitVec.ofBoolListLE bs).getLsbD j.val := BitVec.getLsbD_ofBoolListLE.symm
    _ = _ := (BitVec.getLsbD_cast len (BitVec.ofBoolListLE bs)).symm

def same (a b : W) : Prop := a = b ∨ a = ~~~b
instance (a b : W) : Decidable (same a b) := by unfold same; infer_instance
theorem fromSame {p : List W} {k a b} (hp : fullPool p) (eq : same a b)
    (h : Build (pool p) k (val a)) : Build (pool p) k (val b) := by
  rcases eq with rfl | rfl
  · exact h
  · have hn := negBuild h (closed hp)
    simpa only [invert,BitVec.not_not] using hn

def maps (r : Row → Row) (p q : List W) : Prop := ∀ w ∈ p, changeRows r w ∈ q
instance (r : Row → Row) (p q : List W) : Decidable (maps r p q) :=
  decidable_of_iff (p.all (fun w => q.contains (changeRows r w)) = true)
    (by simp only [maps,List.all_eq_true,List.contains_iff_mem])
theorem getMap {p q : List W} {r : Row → Row} (h : maps r p q) :
    ∀ f, pool p f → pool q (liftF r f) := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,h w hw,valChange r w⟩
theorem mapRule {p q : List W} {t u : W} {d : Nat} (r : Row → Row)
    (hq : fullPool q) (hm : maps r p q) (he : same (changeRows r t) u)
    (child : lower q u d) : lower p t d := by
  intro k h
  have hb := mapBuild r h (getMap hm)
  rw [valChange] at hb
  exact child k (fromSame hq he hb)

def independent (i : Nat) (f : Fn Row) := liftF (pos i false) f = liftF (pos i true) f
theorem indAnd (i : Nat) (u v : Fn Row) (hu : independent i u) (hv : independent i v) :
    independent i (A u v) := funext fun r => congrArg₂ (· && ·) (congrFun hu r) (congrFun hv r)
theorem indNeg (i : Nat) (u : Fn Row) (hu : independent i u) : independent i (N u) :=
  funext fun r => congrArg (fun b => !b) (congrFun hu r)
theorem isInd {i : Nat} {w : W} (e : pw i false w = pw i true w) : independent i (val w) := by
  unfold independent
  rw [valChange,valChange]
  exact congrArg val e
theorem dep {i : Nat} {t : W} (h : pw i false t ≠ pw i true t) : ¬independent i (val t) := by
  intro e
  apply h
  apply valInj
  exact (valChange _ _).symm.trans (e.trans (valChange _ _))
def constant (w : W) : Prop := w = 0 ∨ w = 4294967295
instance (w : W) : Decidable (constant w) := by unfold constant; infer_instance
theorem constWord {w : W} (h : constant w) : ∃ b, val w = K b := by
  rcases h with rfl | rfl
  · exact ⟨false,valK false⟩
  · exact ⟨true,valK true⟩
theorem notConst {i : Nat} {b : Bool} {t : W} (h : ¬constant (pw i b t)) :
    ∀ c, liftF (pos i b) (val t) ≠ K c := by
  intro c e
  apply h
  have he : pw i b t = kw c := valInj ((valChange _ _).symm.trans (e.trans (valK c).symm))
  cases c
  · exact Or.inl he
  · exact Or.inr he
def oneShape (i : Nat) (b : Bool) (p : List W) : Prop :=
  ∀ w ∈ p, pw i false w = pw i true w ∨ constant (pw i b w)
instance (i : Nat) (b : Bool) (p : List W) : Decidable (oneShape i b p) :=
  decidable_of_iff (p.all (fun w => decide (pw i false w = pw i true w ∨ constant (pw i b w))) = true)
    (by simp only [oneShape,List.all_eq_true,decide_eq_true_eq])
theorem oneRule {p q : List W} {t u : W} {d i : Nat} {b : Bool}
    (hq : fullPool q) (hm : maps (pos i b) p q) (hs : oneShape i b p)
    (hd : pw i false t ≠ pw i true t) (hn : ¬constant (pw i b t)) (he : same (pw i b t) u)
    (child : lower q u d) : lower p t (d+1) := by
  intro k h
  have shape : ∀ f, pool p f → independent i f ∨ ∃ c, liftF (pos i b) f = K c := by
    rintro _ ⟨w,hw,rfl⟩
    rcases hs w hw with hi | hc
    · exact Or.inl (isInd hi)
    · obtain ⟨c,eq⟩ := constWord hc
      exact Or.inr ⟨c,(valChange _ _).trans eq⟩
  obtain ⟨v,hv,hb⟩ := saveOne (pos i b) (independent i) (indAnd i) (indNeg i) h (closed hq)
    (getMap hm) shape (dep hd) (notConst hn)
  rw [valChange] at hb
  have := child v (fromSame hq he hb)
  omega

def twoShape (i : Nat) (p : List W) : Prop :=
  ∀ w ∈ p, pw i false w = pw i true w ∨
    (pw i false w = 0 ∧ pw i true w = 4294967295) ∨ (pw i true w = 0 ∧ pw i false w = 4294967295)
instance (i : Nat) (p : List W) : Decidable (twoShape i p) :=
  decidable_of_iff (p.all (fun w => decide (pw i false w = pw i true w ∨
    (pw i false w = 0 ∧ pw i true w = 4294967295) ∨ (pw i true w = 0 ∧ pw i false w = 4294967295))) = true)
    (by simp only [twoShape,List.all_eq_true,decide_eq_true_eq])
theorem atomCase {i : Nat} {w : W} {b : Bool} (z : pw i b w = 0) (o : pw i (!b) w = 4294967295) :
    atom (pos i) (val w) := by
  have zero : liftF (pos i b) (val w) = K false := (valChange _ _).trans ((congrArg val z).trans (valK false))
  have ones : liftF (pos i (!b)) (val w) = K true := (valChange _ _).trans ((congrArg val o).trans (valK true))
  refine ⟨⟨b,zero⟩,?_⟩
  intro c
  by_cases eq : c = b
  · exact ⟨false,eq ▸ zero⟩
  · have h : c = !b := by cases c <;> cases b <;> simp_all
    exact ⟨true,h ▸ ones⟩
theorem twoRule {p : List W} {q : Bool → List W} {t : W} {u : Bool → W} {d i : Nat}
    (hq : ∀ b, fullPool (q b)) (hm : ∀ b, maps (pos i b) p (q b)) (hs : twoShape i p)
    (hd : pw i false t ≠ pw i true t) (hn : ∀ b, ¬constant (pw i b t))
    (he : ∀ b, same (pw i b t) (u b)) (child : ∀ b, lower (q b) (u b) d) : lower p t (d+2) := by
  intro k h
  have shape : ∀ f, pool p f → independent i f ∨ atom (pos i) f := by
    rintro _ ⟨w,hw,rfl⟩
    rcases hs w hw with hi | ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl (isInd hi)
    · exact Or.inr (atomCase (b:=false) a b)
    · exact Or.inr (atomCase (b:=true) a b)
  obtain ⟨b,v,hv,hb⟩ := saveTwo (fun b => pool (q b)) (pos i) (independent i) (indAnd i) (indNeg i) h
    (fun b => closed (hq b)) (fun b => getMap (hm b)) shape (dep hd) (fun b => notConst (hn b))
  rw [valChange] at hb
  have := child b v (fromSame (hq b) (he b) hb)
  omega

def common (p : List W) (cs : List (List W)) : Prop := ∀ c ∈ cs, ∀ w ∈ p, w ∈ c
instance (p : List W) (cs : List (List W)) : Decidable (common p cs) :=
  decidable_of_iff (cs.all (fun c => p.all (fun w => c.contains w)) = true)
    (by simp only [common,List.all_eq_true,List.contains_iff_mem])
def cover (p : List W) (cs : List (List W)) : Prop :=
  ∀ a ∈ p, ∀ b ∈ p, ∃ c ∈ cs, (a &&& b) ∈ c ∧ (~~~(a &&& b)) ∈ c
instance (p : List W) (cs : List (List W)) : Decidable (cover p cs) :=
  decidable_of_iff (p.all (fun a => p.all (fun b => cs.any
    (fun c => c.contains (a &&& b) && c.contains (~~~(a &&& b))))) = true)
    (by simp only [cover,List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.and_eq_true])
def listLower (t : W) (d : Nat) (cs : List (List W)) := ∀ q ∈ cs, lower q t d
theorem emptyLower (t : W) (d : Nat) : listLower t d [] := by simp [listLower]
theorem consLower {t d p cs} (h : lower p t d) (hs : listLower t d cs) : listLower t d (p :: cs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact hs q hq
theorem branch {p : List W} {t : W} {d} (cs : List (List W))
    (hn : t ∉ p) (hp : common p cs) (hc : cover p cs) (children : listLower t d cs) :
    lower p t (d+1) := by
  intro k h
  cases h with
  | done h =>
    obtain ⟨w,hw,eq⟩ := h
    exact (hn ((valInj eq).symm ▸ hw)).elim
  | step hu hv tail =>
    obtain ⟨a,ha,rfl⟩ := hu
    obtain ⟨b,hb,rfl⟩ := hv
    obtain ⟨c,hc',hg,hng⟩ := hc a ha b hb
    have inc : ∀ f, more (pool p) (A (val a) (val b)) f → pool c (liftF id f) := by
      intro f hf
      rcases hf with ⟨z,hz,rfl⟩ | rfl | rfl
      · exact ⟨z,hp c hc' z hz,rfl⟩
      · exact ⟨_,hg,nand a b⟩
      · exact ⟨_,hng,(congrArg N (nand a b)).trans (invert _)⟩
    have w := children c hc' _ (mapBuild id tail inc)
    omega


end SignedWordPool

namespace SignedTiny

open PEqualNP.Outside.L_meta_118935.FreeGateElim PEqualNP.Outside.L_meta_118935.SignedWordPool

inductive Reach : Nat → List W → W → Prop where
  | done {p a} (h : a ∈ p) : Reach 0 p a
  | step {p a b k t} (ha : a ∈ p) (hb : b ∈ p)
      (tail : Reach k ((a &&& b) :: (~~~(a &&& b)) :: p) t) : Reach (k+1) p t

theorem encode {S : Fn Row → Prop} {k f} (h : Build S k f) {t p}
    (eq : f = val t) (rep : ∀ u, S u → pool p u) : Reach k p t := by
  induction h generalizing p with
  | done hf =>
    obtain ⟨w,hw,ew⟩ := rep _ hf
    exact .done ((valInj (ew.symm.trans eq)) ▸ hw)
  | step hu hv _ ih =>
    obtain ⟨a,ha,rfl⟩ := rep _ hu
    obtain ⟨b,hb,rfl⟩ := rep _ hv
    apply Reach.step ha hb
    apply ih eq
    intro z hz
    rcases hz with h | rfl | rfl
    · obtain ⟨u,hu,eu⟩ := rep _ h
      exact ⟨u,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),eu⟩
    · exact ⟨_,List.mem_cons_self ..,nand _ _⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),(congrArg N (nand _ _)).trans (invert _)⟩

theorem grow {k p t} (h : Reach k p t) {q} (inc : ∀ x ∈ p, x ∈ q) : Reach k q t := by
  induction h generalizing q with
  | done h => exact .done (inc _ h)
  | step ha hb tail ih =>
    apply Reach.step (inc _ ha) (inc _ hb)
    apply ih
    intro z hz
    simp only [List.mem_cons] at hz ⊢
    exact hz.imp_right (fun h => h.imp_right (inc z))
theorem pad {k p t} (h : Reach k p t) (z : (0 : W) ∈ p) {l} (le : k ≤ l) : Reach l p t := by
  induction le with
  | refl => exact h
  | step _ ih => exact .step z z (grow ih (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))

def hasPair (care goal : W) (p : List W) : Bool :=
  let t := goal &&& care
  let q := p.filter (fun a => (a &&& t) == t)
  q.any (fun a => q.any (fun b => ((a &&& b) &&& care) == t))
theorem pairOK {a b care goal : W} {p : List W} (ha : a ∈ p) (hb : b ∈ p)
    (eq : (a &&& b) &&& care = goal &&& care) : hasPair care goal p = true := by
  have ea : a &&& (goal &&& care) = goal &&& care := by
    rw [← eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> rfl
  have eb : b &&& (goal &&& care) = goal &&& care := by
    rw [← eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  simp only [hasPair,List.any_eq_true,List.mem_filter,beq_iff_eq]
  exact ⟨a,⟨ha,ea⟩,b,⟨hb,eb⟩,eq⟩

def side (t : W) (p : List W) : Bool :=
  (t == 0 || p.contains t) ||
  (hasPair 4294967295 t p || hasPair 4294967295 (~~~t) p) ||
  p.any (fun h => (t &&& h) == t && (hasPair h t p || hasPair h (~~~t) p))
def two (p : List W) (t : W) := side t p || side (~~~t) p
theorem sideZero (p : List W) : side 0 p = true := by simp [side]
theorem sideAtom {p : List W} {t : W} (h : t ∈ p) : side t p = true := by
  simp [side,h]
theorem sideDirect {p : List W} {a b : W} (ha : a ∈ p) (hb : b ∈ p) :
    side (a &&& b) p = true ∧ side (~~~(a &&& b)) p = true := by
  have h := pairOK (care:=4294967295) ha hb (goal:=a &&& b) rfl
  constructor <;> simp only [side,Bool.or_eq_true,BitVec.not_not]
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
theorem sideJoin {p : List W} {a b h : W} (ha : a ∈ p) (hb : b ∈ p) (hh : h ∈ p) (s : Bool) :
    side ((if s then ~~~(a &&& b) else a &&& b) &&& h) p = true := by
  let v := if s then ~~~(a &&& b) else a &&& b
  have eg : (v &&& h) &&& h = v &&& h := by simp [BitVec.and_assoc]
  have pair : hasPair h (v &&& h) p = true ∨ hasPair h (~~~(v &&& h)) p = true := by
    cases s
    · left
      apply pairOK ha hb
      simp [v,BitVec.and_assoc]
    · right
      apply pairOK ha hb
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [v,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true hi,Bool.true_and]
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases h.getLsbD i <;> rfl
  change side (v &&& h) p = true
  simp only [side,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact Or.inr ⟨h,hh,eg,pair⟩

theorem sideSecond {p : List W} {a b c d : W} (ha : a ∈ p) (hb : b ∈ p)
    (hc : c ∈ (a &&& b) :: (~~~(a &&& b)) :: p)
    (hd : d ∈ (a &&& b) :: (~~~(a &&& b)) :: p) : side (c &&& d) p = true := by
  simp only [List.mem_cons] at hc hd
  rcases hc with rfl | rfl | hc <;> rcases hd with rfl | rfl | hd
  · simpa using (sideDirect ha hb).1
  · simpa using sideZero p
  · exact sideJoin ha hb hd false
  · simpa using sideZero p
  · simpa using (sideDirect ha hb).2
  · exact sideJoin ha hb hd true
  · rw [BitVec.and_comm]
    exact sideJoin ha hb hc false
  · rw [BitVec.and_comm]
    exact sideJoin ha hb hc true
  · exact (sideDirect hc hd).1

theorem twoOK {p : List W} {t : W} (h : Reach 2 p t) : two p t = true := by
  cases h with
  | step ha hb tail =>
    cases tail with
    | step hc hd last =>
      cases last with
      | done hm =>
        simp only [List.mem_cons] at hm
        simp only [two,Bool.or_eq_true]
        rcases hm with rfl | rfl | rfl | rfl | hm
        · exact Or.inl (sideSecond ha hb hc hd)
        · exact Or.inr (by simpa only [BitVec.not_not] using sideSecond ha hb hc hd)
        · exact Or.inl (sideDirect ha hb).1
        · exact Or.inl (sideDirect ha hb).2
        · exact Or.inl (sideAtom hm)

def products (p : List W) : List W := (p.flatMap (fun a => p.map (fun b => a &&& b))).eraseDups
theorem inProducts {p : List W} {a b : W} (ha : a ∈ p) (hb : b ∈ p) : a &&& b ∈ products p := by
  simp only [products,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
  exact ⟨a,ha,b,hb,rfl⟩
def three (p : List W) (t : W) := (products p).any (fun g => two (g :: (~~~g) :: p) t)
theorem threeOK {p : List W} {t : W} (h : Reach 3 p t) : three p t = true := by
  cases h with
  | step ha hb tail => exact List.any_eq_true.mpr ⟨_,inProducts ha hb,twoOK tail⟩
def one (p : List W) (t : W) := p.contains t || hasPair 4294967295 t p || hasPair 4294967295 (~~~t) p
theorem oneOK {p : List W} {t : W} (h : Reach 1 p t) : one p t = true := by
  cases h with
  | step ha hb tail =>
    cases tail with
    | done hm =>
      simp only [List.mem_cons] at hm
      have ph := pairOK (care:=4294967295) ha hb (goal:=_) rfl
      rcases hm with rfl | rfl | hm
      · simp only [one,Bool.or_eq_true]
        exact Or.inl (Or.inr ph)
      · simp only [one,Bool.or_eq_true,BitVec.not_not]
        exact Or.inr ph
      · simp [one,hm]

theorem terminal {p : List W} {t : W} {k : Nat} {f : List W → W → Bool}
    (sound : ∀ {p t}, Reach k p t → f p t = true) (z : (0 : W) ∈ p) (no : f p t = false) : lower p t (k+1) := by
  intro s h
  by_contra! small
  have r := encode h rfl (fun _ hf => hf)
  have result := sound (pad r z (by omega : s ≤ k))
  exact Bool.noConfusion (result.symm.trans no)


end SignedTiny

namespace BowtieOrbits

open PEqualNP.Outside.L_meta_118935.SignedWordPool PEqualNP.Outside.L_meta_118935.SignedTiny
def p0 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p1 : List W := [0,327685,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p2 : List W := [0,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4294967295]
def p3 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p4 : List W := [0,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p5 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p6 : List W := [0,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p7 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p8 : List W := [0,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p9 : List W := [0,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4294967295]
def p10 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p11 : List W := [0,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p12 : List W := [0,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p13 : List W := [0,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p14 : List W := [0,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p15 : List W := [0,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p16 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p17 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p18 : List W := [0,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4294967295]
def p19 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p20 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p21 : List W := [0,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4294967295]
def p22 : List W := [0,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p23 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p24 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p25 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p26 : List W := [0,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294967295]
def p27 : List W := [0,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294967295]
def p28 : List W := [0,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294967295]
def p29 : List W := [0,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294967295]
def p30 : List W := [0,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294967295]
def p31 : List W := [0,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p32 : List W := [0,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p33 : List W := [0,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p34 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p35 : List W := [0,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p36 : List W := [0,255,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040,4294967295]
def p37 : List W := [0,3855,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294963440,4294967295]
def p38 : List W := [0,5570645,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4289396650,4294967295]
def p39 : List W := [0,13107,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294954188,4294967295]
def p40 : List W := [0,21845,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294945450,4294967295]
def p41 : List W := [0,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294967295]
def p42 : List W := [0,43690,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294923605,4294967295]
def p43 : List W := [0,52428,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294914867,4294967295]
def p44 : List W := [0,61680,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294905615,4294967295]
def p45 : List W := [0,65280,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294902015,4294967295]
def p46 : List W := [0,196611,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294770684,4294967295]
def p47 : List W := [0,15,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967280,4294967295]
def p48 : List W := [0,255,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967040,4294967295]
def p49 : List W := [0,3855,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294963440,4294967295]
def p50 : List W := [0,13107,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294954188,4294967295]
def p51 : List W := [0,21845,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294945450,4294967295]
def p52 : List W := [0,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4294967295]
def p53 : List W := [0,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294967295]
def p54 : List W := [0,43690,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294923605,4294967295]
def p55 : List W := [0,11141290,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4283826005,4294967295]
def p56 : List W := [0,52428,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294914867,4294967295]
def p57 : List W := [0,13369548,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4281597747,4294967295]
def p58 : List W := [0,61680,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294905615,4294967295]
def p59 : List W := [0,65280,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294902015,4294967295]
def p60 : List W := [0,16515324,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4278451971,4294967295]
def p61 : List W := [0,65520,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294901775,4294967295]
def p62 : List W := [0,16711935,16843009,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278124286,4278255360,4294967295]
def p63 : List W := [0,65535,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294901760,4294967295]
def p64 : List W := [0,65535,327685,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294901760,4294967295]
def p65 : List W := [0,65535,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294901760,4294967295]
def p66 : List W := [0,16711935,33686018,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4261281277,4278255360,4294967295]
def p67 : List W := [0,65535,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294901760,4294967295]
def p68 : List W := [0,16711935,50332416,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4244634879,4278255360,4294967295]
def p69 : List W := [0,65535,983040,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4293984255,4294901760,4294967295]
def p70 : List W := [0,16711935,50529027,67044351,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4227922944,4244438268,4278255360,4294967295]
def p71 : List W := [0,65535,983055,1048575,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293918720,4293984240,4294901760,4294967295]
def p72 : List W := [0,16711935,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4278255360,4294967295]
def p73 : List W := [0,65535,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294901760,4294967295]
def p74 : List W := [0,65535,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294901760,4294967295]
def p75 : List W := [0,65535,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294901760,4294967295]
def p76 : List W := [0,16711935,50529027,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4244438268,4278255360,4294967295]
def p77 : List W := [0,65535,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294901760,4294967295]
def p78 : List W := [0,16711935,50529027,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4244438268,4278255360,4294967295]
def p79 : List W := [0,65535,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294901760,4294967295]
def p80 : List W := [0,16711935,50529027,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4244438268,4278255360,4294967295]
def p81 : List W := [0,65535,983055,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4293984240,4294901760,4294967295]
def p82 : List W := [0,16711935,50529027,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4244438268,4278255360,4294967295]
def p83 : List W := [0,65535,983055,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4293984240,4294901760,4294967295]
def p84 : List W := [0,65535,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294901760,4294967295]
def p85 : List W := [0,65535,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294901760,4294967295]
def p86 : List W := [0,65535,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294901760,4294967295]
def p87 : List W := [0,65535,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294901760,4294967295]
def p88 : List W := [0,65535,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294901760,4294967295]
def p89 : List W := [0,65535,983055,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4293984240,4294901760,4294967295]
def p90 : List W := [0,65535,983055,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4293984240,4294901760,4294967295]
def p91 : List W := [0,65535,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294901760,4294967295]
def p92 : List W := [0,16843009,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278124286,4294967295]
def p93 : List W := [0,15,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967280,4294967295]
def p94 : List W := [0,50529027,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4244438268,4294967295]
def p95 : List W := [0,255,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967040,4294967295]
def p96 : List W := [0,3855,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294963440,4294967295]
def p97 : List W := [0,4369,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294962926,4294967295]
def p98 : List W := [0,13107,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294954188,4294967295]
def p99 : List W := [0,21845,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294945450,4294967295]
def p100 : List W := [0,43690,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294923605,4294967295]
def p101 : List W := [0,52428,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294914867,4294967295]
def p102 : List W := [0,61166,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294906129,4294967295]
def p103 : List W := [0,61680,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294905615,4294967295]
def p104 : List W := [0,65280,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294902015,4294967295]
def p105 : List W := [0,235802126,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4059165169,4294967295]
def p106 : List W := [0,65520,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294901775,4294967295]
def p107 : List W := [0,65535,65537,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901758,4294901760,4294967295]
def p108 : List W := [0,65535,196611,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294770684,4294901760,4294967295]
def p109 : List W := [0,65535,327685,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294639610,4294901760,4294967295]
def p110 : List W := [0,65535,655370,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294311925,4294901760,4294967295]
def p111 : List W := [0,65535,786444,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294180851,4294901760,4294967295]
def p112 : List W := [0,65535,917518,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294049777,4294901760,4294967295]
def p113 : List W := [0,252645135,269488144,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4025479151,4042322160,4294967295]
def p114 : List W := [0,65535,983040,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4293984255,4294901760,4294967295]
def p115 : List W := [0,252645135,286331153,522133279,858993459,1431655765,2863311530,3435973836,3772834016,4008636142,4042322160,4294967295]
def p116 : List W := [0,65535,983055,1048575,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293918720,4293984240,4294901760,4294967295]
def p117 : List W := [0,65535,983055,1114129,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293853166,4293984240,4294901760,4294967295]
def p118 : List W := [0,65535,983055,3342387,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4291624908,4293984240,4294901760,4294967295]
def p119 : List W := [0,65535,983055,5570645,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4289396650,4293984240,4294901760,4294967295]
def p120 : List W := [0,65535,983055,11141290,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4283826005,4293984240,4294901760,4294967295]
def p121 : List W := [0,65535,983055,13369548,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4281597747,4293984240,4294901760,4294967295]
def p122 : List W := [0,65535,983055,15597806,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4279369489,4293984240,4294901760,4294967295]
def p123 : List W := [0,252645135,286331153,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4008636142,4042322160,4294967295]
def p124 : List W := [0,65535,983055,15728880,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4279238415,4293984240,4294901760,4294967295]
def p125 : List W := [0,252645135,286331153,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4008636142,4042322160,4294967295]
def p126 : List W := [0,65535,983055,16711680,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4278255615,4293984240,4294901760,4294967295]
def p127 : List W := [0,252645135,286331153,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4008636142,4042322160,4294967295]
def p128 : List W := [0,65535,983055,16711935,16777215,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278190080,4278255360,4293984240,4294901760,4294967295]
def p129 : List W := [0,65535,983055,16711935,16843009,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278124286,4278255360,4293984240,4294901760,4294967295]
def p130 : List W := [0,65535,983055,16711935,50529027,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4244438268,4278255360,4293984240,4294901760,4294967295]
def p131 : List W := [0,65535,983055,16711935,84215045,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4210752250,4278255360,4293984240,4294901760,4294967295]
def p132 : List W := [0,65535,983055,16711935,168430090,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4126537205,4278255360,4293984240,4294901760,4294967295]
def p133 : List W := [0,65535,983055,16711935,202116108,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4092851187,4278255360,4293984240,4294901760,4294967295]
def p134 : List W := [0,65535,983055,16711935,235802126,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4059165169,4278255360,4293984240,4294901760,4294967295]
def p135 : List W := [0,65535,983055,16711935,251662080,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4043305215,4278255360,4293984240,4294901760,4294967295]
def p136 : List W := [0,65535,983055,16711935,252641280,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4042326015,4278255360,4293984240,4294901760,4294967295]
def p137 : List W := [0,65535,983055,16711935,252645135,252706815,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042260480,4042322160,4278255360,4293984240,4294901760,4294967295]
def p138 : List W := [0,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4294967295]
def p139 : List W := [0,65535,983055,16711935,252645135,268374015,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4026593280,4042322160,4278255360,4293984240,4294901760,4294967295]
def p140 : List W := [0,65535,983055,16711935,252645135,269488144,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4025479151,4042322160,4278255360,4293984240,4294901760,4294967295]
def p141 : List W := [0,65535,983055,16711935,252645135,285217024,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4009750271,4042322160,4278255360,4293984240,4294901760,4294967295]
def p142 : List W := [0,65535,983055,16711935,252645135,286265616,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4008701679,4042322160,4278255360,4293984240,4294901760,4294967295]
def p143 : List W := [0,65535,983055,16711935,252645135,286326784,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4008640511,4042322160,4278255360,4293984240,4294901760,4294967295]
def p144 : List W := [0,65535,983055,16711935,252645135,286331153,286392319,858993459,1431655765,2863311530,3435973836,4008574976,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p145 : List W := [0,16711935,50529027,252645135,858993459,1431655765,1465341783,2829625512,2863311530,3435973836,4042322160,4244438268,4278255360,4294967295]
def p146 : List W := [0,65535,983055,16711935,252645135,286331153,287248671,858993459,1431655765,2863311530,3435973836,4007718624,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p147 : List W := [0,65535,983055,16711935,252645135,286331153,301928959,858993459,1431655765,2863311530,3435973836,3993038336,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p148 : List W := [0,65535,983055,16711935,252645135,286331153,522133279,858993459,1431655765,2863311530,3435973836,3772834016,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p149 : List W := [0,65535,983055,16711935,252645135,286331153,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p150 : List W := [0,65535,983055,16711935,252645135,286331153,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p151 : List W := [0,65535,983055,16711935,252645135,286331153,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p152 : List W := [0,65535,983055,16711935,252645135,286331153,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p153 : List W := [0,65535,983055,16711935,252645135,286331153,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p154 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p155 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p156 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p157 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p158 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p159 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p160 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p161 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p162 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p163 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p164 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p165 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p166 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p167 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p168 : List W := [0,65535,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901760,4294967295]
def p169 : List W := [0,65535,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294901760,4294967295]
def p170 : List W := [0,16711935,50529027,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4244438268,4278255360,4294967295]
def p171 : List W := [0,65535,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294901760,4294967295]
def p172 : List W := [0,65535,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294901760,4294967295]
def p173 : List W := [0,16711935,50529027,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4244438268,4278255360,4294967295]
def p174 : List W := [0,65535,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294901760,4294967295]
def p175 : List W := [0,16711935,50529027,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4244438268,4278255360,4294967295]
def p176 : List W := [0,65535,983055,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4293984240,4294901760,4294967295]
def p177 : List W := [0,65535,983055,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p178 : List W := [0,65535,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p179 : List W := [0,65535,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p180 : List W := [0,65535,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p181 : List W := [0,65535,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p182 : List W := [0,65535,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p183 : List W := [0,65535,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p184 : List W := [0,65535,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p185 : List W := [0,65535,983055,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p186 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p187 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p188 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p189 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p190 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p191 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p192 : List W := [0,327685,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294639610,4294967295]
def p193 : List W := [0,51,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967244,4294967295]
def p194 : List W := [0,255,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967040,4294967295]
def p195 : List W := [0,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294967295]
def p196 : List W := [0,3855,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294963440,4294967295]
def p197 : List W := [0,13107,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294954188,4294967295]
def p198 : List W := [0,21845,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294945450,4294967295]
def p199 : List W := [0,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p200 : List W := [0,43690,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294923605,4294967295]
def p201 : List W := [0,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4294967295]
def p202 : List W := [0,52428,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294914867,4294967295]
def p203 : List W := [0,13369548,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4281597747,4294967295]
def p204 : List W := [0,61680,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294905615,4294967295]
def p205 : List W := [0,65280,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294902015,4294967295]
def p206 : List W := [0,16384250,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278583045,4294967295]
def p207 : List W := [0,65484,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294901811,4294967295]
def p208 : List W := [0,16711935,16843009,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278124286,4278255360,4294967295]
def p209 : List W := [0,65535,196611,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294770684,4294901760,4294967295]
def p210 : List W := [0,65535,1114129,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293853166,4294901760,4294967295]
def p211 : List W := [0,65535,2228258,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4292739037,4294901760,4294967295]
def p212 : List W := [0,16711935,67372036,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4227595259,4278255360,4294967295]
def p213 : List W := [0,65535,3145776,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4291821519,4294901760,4294967295]
def p214 : List W := [0,16711935,83887360,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4211079935,4278255360,4294967295]
def p215 : List W := [0,65535,3342336,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4291624959,4294901760,4294967295]
def p216 : List W := [0,16711935,84215045,100599295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4194368000,4210752250,4278255360,4294967295]
def p217 : List W := [0,65535,3342387,3407871,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291559424,4291624908,4294901760,4294967295]
def p218 : List W := [0,65535,3342387,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4291624908,4294901760,4294967295]
def p219 : List W := [0,65535,3342387,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4291624908,4294901760,4294967295]
def p220 : List W := [0,16711935,84215045,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4210752250,4278255360,4294967295]
def p221 : List W := [0,65535,3342387,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4291624908,4294901760,4294967295]
def p222 : List W := [0,16711935,84215045,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4210752250,4278255360,4294967295]
def p223 : List W := [0,65535,3342387,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4291624908,4294901760,4294967295]
def p224 : List W := [0,16711935,84215045,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4210752250,4278255360,4294967295]
def p225 : List W := [0,65535,3342387,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4291624908,4294901760,4294967295]
def p226 : List W := [0,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4294967295]
def p227 : List W := [0,65535,3342387,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4291624908,4294901760,4294967295]
def p228 : List W := [0,65535,3342387,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4291624908,4294901760,4294967295]
def p229 : List W := [0,51,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967244,4294967295]
def p230 : List W := [0,255,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967040,4294967295]
def p231 : List W := [0,1285,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294966010,4294967295]
def p232 : List W := [0,3855,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294963440,4294967295]
def p233 : List W := [0,13107,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294954188,4294967295]
def p234 : List W := [0,21845,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294945450,4294967295]
def p235 : List W := [0,43690,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294923605,4294967295]
def p236 : List W := [0,52428,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294914867,4294967295]
def p237 : List W := [0,61680,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294905615,4294967295]
def p238 : List W := [0,64250,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294903045,4294967295]
def p239 : List W := [0,65280,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294902015,4294967295]
def p240 : List W := [0,65484,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294901811,4294967295]
def p241 : List W := [0,65535,65537,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901758,4294901760,4294967295]
def p242 : List W := [0,65535,196611,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294770684,4294901760,4294967295]
def p243 : List W := [0,65535,327685,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294639610,4294901760,4294967295]
def p244 : List W := [0,65535,983055,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4293984240,4294901760,4294967295]
def p245 : List W := [0,65535,1114129,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4293853166,4294901760,4294967295]
def p246 : List W := [0,65535,2228258,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4292739037,4294901760,4294967295]
def p247 : List W := [0,65535,3145776,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291821519,4294901760,4294967295]
def p248 : List W := [0,65535,3276850,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291690445,4294901760,4294967295]
def p249 : List W := [0,65535,3342336,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291624959,4294901760,4294967295]
def p250 : List W := [0,65535,3342387,3407871,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291559424,4291624908,4294901760,4294967295]
def p251 : List W := [0,65535,3342387,5570645,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4289396650,4291624908,4294901760,4294967295]
def p252 : List W := [0,65535,3342387,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4291624908,4294901760,4294967295]
def p253 : List W := [0,65535,3342387,13369548,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4281597747,4291624908,4294901760,4294967295]
def p254 : List W := [0,65535,3342387,15728880,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4279238415,4291624908,4294901760,4294967295]
def p255 : List W := [0,65535,3342387,16384250,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278583045,4291624908,4294901760,4294967295]
def p256 : List W := [0,65535,3342387,16711680,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278255615,4291624908,4294901760,4294967295]
def p257 : List W := [0,65535,3342387,16711935,16777215,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278190080,4278255360,4291624908,4294901760,4294967295]
def p258 : List W := [0,65535,3342387,16711935,16843009,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278124286,4278255360,4291624908,4294901760,4294967295]
def p259 : List W := [0,65535,3342387,16711935,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4278255360,4291624908,4294901760,4294967295]
def p260 : List W := [0,65535,3342387,16711935,67372036,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4227595259,4278255360,4291624908,4294901760,4294967295]
def p261 : List W := [0,65535,3342387,16711935,83887360,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4211079935,4278255360,4291624908,4294901760,4294967295]
def p262 : List W := [0,65535,3342387,16711935,84149508,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4210817787,4278255360,4291624908,4294901760,4294967295]
def p263 : List W := [0,65535,3342387,16711935,84213760,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4210753535,4278255360,4291624908,4294901760,4294967295]
def p264 : List W := [0,65535,3342387,16711935,84215045,84279295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210688000,4210752250,4278255360,4291624908,4294901760,4294967295]
def p265 : List W := [0,16711935,84215045,252645135,858993459,926365495,1431655765,2863311530,3368601800,3435973836,4042322160,4210752250,4278255360,4294967295]
def p266 : List W := [0,65535,3342387,16711935,84215045,87491895,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4207475400,4210752250,4278255360,4291624908,4294901760,4294967295]
def p267 : List W := [0,16711935,252645135,286331153,522133279,858993459,1431655765,2863311530,3435973836,3772834016,4008636142,4042322160,4278255360,4294967295]
def p268 : List W := [0,65535,3342387,16711935,84215045,100599295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4194368000,4210752250,4278255360,4291624908,4294901760,4294967295]
def p269 : List W := [0,65535,3342387,16711935,84215045,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4210752250,4278255360,4291624908,4294901760,4294967295]
def p270 : List W := [0,65535,3342387,16711935,84215045,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4210752250,4278255360,4291624908,4294901760,4294967295]
def p271 : List W := [0,65535,3342387,16711935,84215045,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4210752250,4278255360,4291624908,4294901760,4294967295]
def p272 : List W := [0,65535,3342387,16711935,84215045,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4210752250,4278255360,4291624908,4294901760,4294967295]
def p273 : List W := [0,65535,3342387,16711935,84215045,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4210752250,4278255360,4291624908,4294901760,4294967295]
def p274 : List W := [0,65535,3342387,16711935,84215045,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p275 : List W := [0,65535,3342387,16711935,84215045,252645135,255790911,858993459,1431655765,2863311530,3435973836,4039176384,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p276 : List W := [0,65535,3342387,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p277 : List W := [0,65535,3342387,16711935,84215045,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p278 : List W := [0,65535,3342387,16711935,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p279 : List W := [0,65535,3342387,16711935,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p280 : List W := [0,65535,3342387,16711935,84215045,252645135,842150450,858993459,1431655765,2863311530,3435973836,3452816845,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p281 : List W := [0,65535,3342387,16711935,84215045,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p282 : List W := [0,65535,3342387,16711935,84215045,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p283 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p284 : List W := [0,16711935,84215045,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p285 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p286 : List W := [0,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p287 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,926365495,1431655765,2863311530,3368601800,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p288 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p289 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p290 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p291 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p292 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1430541636,1431655765,2863311530,2864425659,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p293 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p294 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p295 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1433884023,2861083272,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p296 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p297 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p298 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p299 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p300 : List W := [0,65535,3342387,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4291624908,4294901760,4294967295]
def p301 : List W := [0,16711935,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4278255360,4294967295]
def p302 : List W := [0,65535,3342387,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4291624908,4294901760,4294967295]
def p303 : List W := [0,16711935,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4278255360,4294967295]
def p304 : List W := [0,65535,3342387,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4291624908,4294901760,4294967295]
def p305 : List W := [0,16711935,84215045,252645135,842150450,858993459,1431655765,2863311530,3435973836,3452816845,4042322160,4210752250,4278255360,4294967295]
def p306 : List W := [0,65535,3342387,16711935,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4278255360,4291624908,4294901760,4294967295]
def p307 : List W := [0,16711935,84215045,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4210752250,4278255360,4294967295]
def p308 : List W := [0,65535,3342387,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4291624908,4294901760,4294967295]
def p309 : List W := [0,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4294967295]
def p310 : List W := [0,65535,3342387,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4291624908,4294901760,4294967295]
def p311 : List W := [0,65535,3342387,16711935,252645135,255790911,858993459,1431655765,2863311530,3435973836,4039176384,4042322160,4278255360,4291624908,4294901760,4294967295]
def p312 : List W := [0,65535,3342387,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4291624908,4294901760,4294967295]
def p313 : List W := [0,65535,3342387,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4291624908,4294901760,4294967295]
def p314 : List W := [0,65535,3342387,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4291624908,4294901760,4294967295]
def p315 : List W := [0,16711935,84215045,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4210752250,4278255360,4294967295]
def p316 : List W := [0,65535,3342387,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4291624908,4294901760,4294967295]
def p317 : List W := [0,65535,3342387,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4291624908,4294901760,4294967295]
def p318 : List W := [0,65535,3342387,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4291624908,4294901760,4294967295]
def p319 : List W := [0,65535,3342387,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p320 : List W := [0,65535,3342387,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p321 : List W := [0,65535,3342387,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p322 : List W := [0,65535,3342387,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p323 : List W := [0,65535,3342387,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p324 : List W := [0,65535,3342387,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p325 : List W := [0,65535,3342387,16711935,252645135,858993459,1430541636,1431655765,2863311530,2864425659,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p326 : List W := [0,65535,3342387,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p327 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p328 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1433884023,2861083272,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p329 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p330 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p331 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p332 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p333 : List W := [0,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4294967295]
def p334 : List W := [0,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4294967295]
def p335 : List W := [0,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4294967295]
def p336 : List W := [0,65535,5570645,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4289396650,4294901760,4294967295]
def p337 : List W := [0,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4294967295]
def p338 : List W := [0,65535,5570645,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4289396650,4294901760,4294967295]
def p339 : List W := [0,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4294967295]
def p340 : List W := [0,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4294967295]
def p341 : List W := [0,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4294967295]
def p342 : List W := [0,65535,5570645,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p343 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p344 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p345 : List W := [0,65535,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4294901760,4294967295]
def p346 : List W := [0,65535,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4294901760,4294967295]
def p347 : List W := [0,65535,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4294901760,4294967295]
def p348 : List W := [0,65535,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4294901760,4294967295]
def p349 : List W := [0,65535,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760,4294967295]
def p350 : List W := [0,65535,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760,4294967295]
def p351 : List W := [0,65535,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p352 : List W := [0,65535,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4294901760,4294967295]
def p353 : List W := [0,65535,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4294901760,4294967295]
def p354 : List W := [0,65535,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4294901760,4294967295]
def p355 : List W := [0,65535,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4294901760,4294967295]
def p356 : List W := [0,65535,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4294901760,4294967295]
def p357 : List W := [0,65535,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4294901760,4294967295]
def p358 : List W := [0,65535,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760,4294967295]
def p359 : List W := [0,65535,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4294901760,4294967295]
def p360 : List W := [0,65535,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4294901760,4294967295]
def p361 : List W := [0,65535,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4294901760,4294967295]
def p362 : List W := [0,65535,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4294901760,4294967295]
def p363 : List W := [0,65535,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760,4294967295]
def p364 : List W := [0,65535,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760,4294967295]
def p365 : List W := [0,65535,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760,4294967295]
def p366 : List W := [0,65535,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4294901760,4294967295]
def p367 : List W := [0,65535,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4294901760,4294967295]
def p368 : List W := [0,65535,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4294901760,4294967295]
def p369 : List W := [0,65535,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4294901760,4294967295]
def p370 : List W := [0,65535,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p371 : List W := [0,65535,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p372 : List W := [0,65535,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p373 : List W := [0,65535,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p374 : List W := [0,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def move0 : Row → Row := ![0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7]
def move1 : Row → Row := ![0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7]
def move2 : Row → Row := ![0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15,0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15]
def move3 : Row → Row := ![0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15,0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15]
def move4 : Row → Row := ![0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15,0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15]
def move5 : Row → Row := ![0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15,0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15]
def move6 : Row → Row := ![0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31]
def move7 : Row → Row := ![0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15,16,20,24,28,17,21,25,29,18,22,26,30,19,23,27,31]
def move8 : Row → Row := ![0,4,8,12,2,6,10,14,1,5,9,13,3,7,11,15,16,20,24,28,18,22,26,30,17,21,25,29,19,23,27,31]
def move9 : Row → Row := ![0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15,16,18,17,19,20,22,21,23,24,26,25,27,28,30,29,31]
def move10 : Row → Row := ![0,8,4,12,1,9,5,13,2,10,6,14,3,11,7,15,16,24,20,28,17,25,21,29,18,26,22,30,19,27,23,31]
def move11 : Row → Row := ![0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15,16,18,17,19,24,26,25,27,20,22,21,23,28,30,29,31]
def move12 : Row → Row := ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15,16,24,20,28,18,26,22,30,17,25,21,29,19,27,23,31]
def move13 : Row → Row := ![0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15]
set_option maxRecDepth 4096 in
theorem closedp0 : fullPool p0 := by decide
set_option maxRecDepth 4096 in
theorem closedp100 : fullPool p100 := by decide
set_option maxRecDepth 4096 in
theorem closedp105 : fullPool p105 := by decide
set_option maxRecDepth 4096 in
theorem closedp106 : fullPool p106 := by decide
set_option maxRecDepth 4096 in
theorem closedp109 : fullPool p109 := by decide
set_option maxRecDepth 4096 in
theorem closedp11 : fullPool p11 := by decide
set_option maxRecDepth 4096 in
theorem closedp110 : fullPool p110 := by decide
set_option maxRecDepth 4096 in
theorem closedp112 : fullPool p112 := by decide
set_option maxRecDepth 4096 in
theorem closedp113 : fullPool p113 := by decide
set_option maxRecDepth 4096 in
theorem closedp114 : fullPool p114 := by decide
set_option maxRecDepth 4096 in
theorem closedp115 : fullPool p115 := by decide
set_option maxRecDepth 4096 in
theorem closedp116 : fullPool p116 := by decide
set_option maxRecDepth 4096 in
theorem closedp119 : fullPool p119 := by decide
set_option maxRecDepth 4096 in
theorem closedp12 : fullPool p12 := by decide
set_option maxRecDepth 4096 in
theorem closedp120 : fullPool p120 := by decide
set_option maxRecDepth 4096 in
theorem closedp123 : fullPool p123 := by decide
set_option maxRecDepth 4096 in
theorem closedp124 : fullPool p124 := by decide
set_option maxRecDepth 4096 in
theorem closedp125 : fullPool p125 := by decide
set_option maxRecDepth 4096 in
theorem closedp126 : fullPool p126 := by decide
set_option maxRecDepth 4096 in
theorem closedp127 : fullPool p127 := by decide
set_option maxRecDepth 4096 in
theorem closedp128 : fullPool p128 := by decide
set_option maxRecDepth 4096 in
theorem closedp13 : fullPool p13 := by decide
set_option maxRecDepth 4096 in
theorem closedp138 : fullPool p138 := by decide
set_option maxRecDepth 4096 in
theorem closedp139 : fullPool p139 := by decide
set_option maxRecDepth 4096 in
theorem closedp145 : fullPool p145 := by decide
set_option maxRecDepth 4096 in
theorem closedp161 : fullPool p161 := by decide
set_option maxRecDepth 4096 in
theorem closedp164 : fullPool p164 := by decide
set_option maxRecDepth 4096 in
theorem closedp165 : fullPool p165 := by decide
set_option maxRecDepth 4096 in
theorem closedp169 : fullPool p169 := by decide
set_option maxRecDepth 4096 in
theorem closedp17 : fullPool p17 := by decide
set_option maxRecDepth 4096 in
theorem closedp170 : fullPool p170 := by decide
set_option maxRecDepth 4096 in
theorem closedp171 : fullPool p171 := by decide
set_option maxRecDepth 4096 in
theorem closedp173 : fullPool p173 := by decide
set_option maxRecDepth 4096 in
theorem closedp174 : fullPool p174 := by decide
set_option maxRecDepth 4096 in
theorem closedp175 : fullPool p175 := by decide
set_option maxRecDepth 4096 in
theorem closedp176 : fullPool p176 := by decide
set_option maxRecDepth 4096 in
theorem closedp18 : fullPool p18 := by decide
set_option maxRecDepth 4096 in
theorem closedp186 : fullPool p186 := by decide
set_option maxRecDepth 4096 in
theorem closedp187 : fullPool p187 := by decide
set_option maxRecDepth 4096 in
theorem closedp188 : fullPool p188 := by decide
set_option maxRecDepth 4096 in
theorem closedp19 : fullPool p19 := by decide
set_option maxRecDepth 4096 in
theorem closedp191 : fullPool p191 := by decide
set_option maxRecDepth 4096 in
theorem closedp192 : fullPool p192 := by decide
set_option maxRecDepth 4096 in
theorem closedp194 : fullPool p194 := by decide
set_option maxRecDepth 4096 in
theorem closedp195 : fullPool p195 := by decide
set_option maxRecDepth 4096 in
theorem closedp196 : fullPool p196 := by decide
set_option maxRecDepth 4096 in
theorem closedp199 : fullPool p199 := by decide
set_option maxRecDepth 4096 in
theorem closedp2 : fullPool p2 := by decide
set_option maxRecDepth 4096 in
theorem closedp20 : fullPool p20 := by decide
set_option maxRecDepth 4096 in
theorem closedp201 : fullPool p201 := by decide
set_option maxRecDepth 4096 in
theorem closedp202 : fullPool p202 := by decide
set_option maxRecDepth 4096 in
theorem closedp203 : fullPool p203 := by decide
set_option maxRecDepth 4096 in
theorem closedp204 : fullPool p204 := by decide
set_option maxRecDepth 4096 in
theorem closedp206 : fullPool p206 := by decide
set_option maxRecDepth 4096 in
theorem closedp208 : fullPool p208 := by decide
set_option maxRecDepth 4096 in
theorem closedp209 : fullPool p209 := by decide
set_option maxRecDepth 4096 in
theorem closedp21 : fullPool p21 := by decide
set_option maxRecDepth 4096 in
theorem closedp212 : fullPool p212 := by decide
set_option maxRecDepth 4096 in
theorem closedp213 : fullPool p213 := by decide
set_option maxRecDepth 4096 in
theorem closedp214 : fullPool p214 := by decide
set_option maxRecDepth 4096 in
theorem closedp216 : fullPool p216 := by decide
set_option maxRecDepth 4096 in
theorem closedp22 : fullPool p22 := by decide
set_option maxRecDepth 4096 in
theorem closedp220 : fullPool p220 := by decide
set_option maxRecDepth 4096 in
theorem closedp221 : fullPool p221 := by decide
set_option maxRecDepth 4096 in
theorem closedp222 : fullPool p222 := by decide
set_option maxRecDepth 4096 in
theorem closedp223 : fullPool p223 := by decide
set_option maxRecDepth 4096 in
theorem closedp224 : fullPool p224 := by decide
set_option maxRecDepth 4096 in
theorem closedp225 : fullPool p225 := by decide
set_option maxRecDepth 4096 in
theorem closedp226 : fullPool p226 := by decide
set_option maxRecDepth 4096 in
theorem closedp227 : fullPool p227 := by decide
set_option maxRecDepth 4096 in
theorem closedp229 : fullPool p229 := by decide
set_option maxRecDepth 4096 in
theorem closedp23 : fullPool p23 := by decide
set_option maxRecDepth 4096 in
theorem closedp230 : fullPool p230 := by decide
set_option maxRecDepth 4096 in
theorem closedp235 : fullPool p235 := by decide
set_option maxRecDepth 4096 in
theorem closedp238 : fullPool p238 := by decide
set_option maxRecDepth 4096 in
theorem closedp24 : fullPool p24 := by decide
set_option maxRecDepth 4096 in
theorem closedp242 : fullPool p242 := by decide
set_option maxRecDepth 4096 in
theorem closedp244 : fullPool p244 := by decide
set_option maxRecDepth 4096 in
theorem closedp246 : fullPool p246 := by decide
set_option maxRecDepth 4096 in
theorem closedp248 : fullPool p248 := by decide
set_option maxRecDepth 4096 in
theorem closedp249 : fullPool p249 := by decide
set_option maxRecDepth 4096 in
theorem closedp25 : fullPool p25 := by decide
set_option maxRecDepth 4096 in
theorem closedp250 : fullPool p250 := by decide
set_option maxRecDepth 4096 in
theorem closedp251 : fullPool p251 := by decide
set_option maxRecDepth 4096 in
theorem closedp252 : fullPool p252 := by decide
set_option maxRecDepth 4096 in
theorem closedp253 : fullPool p253 := by decide
set_option maxRecDepth 4096 in
theorem closedp254 : fullPool p254 := by decide
set_option maxRecDepth 4096 in
theorem closedp255 : fullPool p255 := by decide
set_option maxRecDepth 4096 in
theorem closedp256 : fullPool p256 := by decide
set_option maxRecDepth 4096 in
theorem closedp257 : fullPool p257 := by decide
set_option maxRecDepth 4096 in
theorem closedp26 : fullPool p26 := by decide
set_option maxRecDepth 4096 in
theorem closedp265 : fullPool p265 := by decide
set_option maxRecDepth 4096 in
theorem closedp267 : fullPool p267 := by decide
set_option maxRecDepth 4096 in
theorem closedp268 : fullPool p268 := by decide
set_option maxRecDepth 4096 in
theorem closedp276 : fullPool p276 := by decide
set_option maxRecDepth 4096 in
theorem closedp284 : fullPool p284 := by decide
set_option maxRecDepth 4096 in
theorem closedp285 : fullPool p285 := by decide
set_option maxRecDepth 4096 in
theorem closedp286 : fullPool p286 := by decide
set_option maxRecDepth 4096 in
theorem closedp288 : fullPool p288 := by decide
set_option maxRecDepth 4096 in
theorem closedp3 : fullPool p3 := by decide
set_option maxRecDepth 4096 in
theorem closedp301 : fullPool p301 := by decide
set_option maxRecDepth 4096 in
theorem closedp302 : fullPool p302 := by decide
set_option maxRecDepth 4096 in
theorem closedp303 : fullPool p303 := by decide
set_option maxRecDepth 4096 in
theorem closedp304 : fullPool p304 := by decide
set_option maxRecDepth 4096 in
theorem closedp305 : fullPool p305 := by decide
set_option maxRecDepth 4096 in
theorem closedp306 : fullPool p306 := by decide
set_option maxRecDepth 4096 in
theorem closedp307 : fullPool p307 := by decide
set_option maxRecDepth 4096 in
theorem closedp308 : fullPool p308 := by decide
set_option maxRecDepth 4096 in
theorem closedp309 : fullPool p309 := by decide
set_option maxRecDepth 4096 in
theorem closedp310 : fullPool p310 := by decide
set_option maxRecDepth 4096 in
theorem closedp311 : fullPool p311 := by decide
set_option maxRecDepth 4096 in
theorem closedp315 : fullPool p315 := by decide
set_option maxRecDepth 4096 in
theorem closedp316 : fullPool p316 := by decide
set_option maxRecDepth 4096 in
theorem closedp321 : fullPool p321 := by decide
set_option maxRecDepth 4096 in
theorem closedp332 : fullPool p332 := by decide
set_option maxRecDepth 4096 in
theorem closedp333 : fullPool p333 := by decide
set_option maxRecDepth 4096 in
theorem closedp334 : fullPool p334 := by decide
set_option maxRecDepth 4096 in
theorem closedp335 : fullPool p335 := by decide
set_option maxRecDepth 4096 in
theorem closedp336 : fullPool p336 := by decide
set_option maxRecDepth 4096 in
theorem closedp337 : fullPool p337 := by decide
set_option maxRecDepth 4096 in
theorem closedp338 : fullPool p338 := by decide
set_option maxRecDepth 4096 in
theorem closedp339 : fullPool p339 := by decide
set_option maxRecDepth 4096 in
theorem closedp340 : fullPool p340 := by decide
set_option maxRecDepth 4096 in
theorem closedp341 : fullPool p341 := by decide
set_option maxRecDepth 4096 in
theorem closedp342 : fullPool p342 := by decide
set_option maxRecDepth 4096 in
theorem closedp343 : fullPool p343 := by decide
set_option maxRecDepth 4096 in
theorem closedp345 : fullPool p345 := by decide
set_option maxRecDepth 4096 in
theorem closedp347 : fullPool p347 := by decide
set_option maxRecDepth 4096 in
theorem closedp348 : fullPool p348 := by decide
set_option maxRecDepth 4096 in
theorem closedp35 : fullPool p35 := by decide
set_option maxRecDepth 4096 in
theorem closedp357 : fullPool p357 := by decide
set_option maxRecDepth 4096 in
theorem closedp36 : fullPool p36 := by decide
set_option maxRecDepth 4096 in
theorem closedp363 : fullPool p363 := by decide
set_option maxRecDepth 4096 in
theorem closedp364 : fullPool p364 := by decide
set_option maxRecDepth 4096 in
theorem closedp38 : fullPool p38 := by decide
set_option maxRecDepth 4096 in
theorem closedp41 : fullPool p41 := by decide
set_option maxRecDepth 4096 in
theorem closedp42 : fullPool p42 := by decide
set_option maxRecDepth 4096 in
theorem closedp46 : fullPool p46 := by decide
set_option maxRecDepth 4096 in
theorem closedp48 : fullPool p48 := by decide
set_option maxRecDepth 4096 in
theorem closedp5 : fullPool p5 := by decide
set_option maxRecDepth 4096 in
theorem closedp50 : fullPool p50 := by decide
set_option maxRecDepth 4096 in
theorem closedp52 : fullPool p52 := by decide
set_option maxRecDepth 4096 in
theorem closedp53 : fullPool p53 := by decide
set_option maxRecDepth 4096 in
theorem closedp54 : fullPool p54 := by decide
set_option maxRecDepth 4096 in
theorem closedp55 : fullPool p55 := by decide
set_option maxRecDepth 4096 in
theorem closedp57 : fullPool p57 := by decide
set_option maxRecDepth 4096 in
theorem closedp58 : fullPool p58 := by decide
set_option maxRecDepth 4096 in
theorem closedp60 : fullPool p60 := by decide
set_option maxRecDepth 4096 in
theorem closedp62 : fullPool p62 := by decide
set_option maxRecDepth 4096 in
theorem closedp63 : fullPool p63 := by decide
set_option maxRecDepth 4096 in
theorem closedp65 : fullPool p65 := by decide
set_option maxRecDepth 4096 in
theorem closedp66 : fullPool p66 := by decide
set_option maxRecDepth 4096 in
theorem closedp68 : fullPool p68 := by decide
set_option maxRecDepth 4096 in
theorem closedp7 : fullPool p7 := by decide
set_option maxRecDepth 4096 in
theorem closedp70 : fullPool p70 := by decide
set_option maxRecDepth 4096 in
theorem closedp72 : fullPool p72 := by decide
set_option maxRecDepth 4096 in
theorem closedp73 : fullPool p73 := by decide
set_option maxRecDepth 4096 in
theorem closedp75 : fullPool p75 := by decide
set_option maxRecDepth 4096 in
theorem closedp76 : fullPool p76 := by decide
set_option maxRecDepth 4096 in
theorem closedp78 : fullPool p78 := by decide
set_option maxRecDepth 4096 in
theorem closedp79 : fullPool p79 := by decide
set_option maxRecDepth 4096 in
theorem closedp80 : fullPool p80 := by decide
set_option maxRecDepth 4096 in
theorem closedp81 : fullPool p81 := by decide
set_option maxRecDepth 4096 in
theorem closedp82 : fullPool p82 := by decide
set_option maxRecDepth 4096 in
theorem closedp83 : fullPool p83 := by decide
set_option maxRecDepth 4096 in
theorem closedp9 : fullPool p9 := by decide
set_option maxRecDepth 4096 in
theorem closedp92 : fullPool p92 := by decide
set_option maxRecDepth 4096 in
theorem closedp93 : fullPool p93 := by decide
set_option maxRecDepth 4096 in
theorem closedp94 : fullPool p94 := by decide
set_option maxRecDepth 4096 in
theorem closedp95 : fullPool p95 := by decide
set_option maxRecDepth 4096 in
theorem r0 : lower p0 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r2 : lower p2 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r3 : lower p3 24576375 4 := by
  exact mapRule (pos 2 false) closedp2 (by decide) (by decide) r2
set_option maxRecDepth 4096 in
theorem r6 : lower p5 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r8 : lower p7 24576375 4 := by
  exact mapRule (pos 2 false) closedp2 (by decide) (by decide) r2
set_option maxRecDepth 4096 in
theorem r10 : lower p9 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r11 : lower p10 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r12 : lower p11 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r14 : lower p13 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r16 : lower p15 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r17 : lower p16 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r18 : lower p17 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s19 : lower p18 387389207 4 := by
  exact mapRule move0 closedp2 (by decide) (by decide) r2
set_option maxRecDepth 4096 in
theorem r20 : lower p19 24576375 4 := by
  exact mapRule (pos 2 false) closedp18 (by decide) (by decide) s19
set_option maxRecDepth 4096 in
theorem r21 : lower p20 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem s22 : lower p21 387389207 4 := by
  exact mapRule move1 closedp2 (by decide) (by decide) r2
set_option maxRecDepth 4096 in
theorem r23 : lower p22 24576375 4 := by
  exact mapRule (pos 2 false) closedp21 (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r24 : lower p23 24576375 4 := by
  exact mapRule (pos 2 false) closedp21 (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r25 : lower p24 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r26 : lower p25 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r27 : lower p26 24576375 4 := by
  exact mapRule (pos 2 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r37 : lower p34 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s1 : lower p1 24576375 4 := by
  exact mapRule move2 closedp0 (by decide) (by decide) r0
set_option maxRecDepth 4096 in
theorem s5 : lower p4 24576375 4 := by
  exact mapRule move2 closedp3 (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem s7 : lower p6 24576375 4 := by
  exact mapRule move2 closedp5 (by decide) (by decide) r6
set_option maxRecDepth 4096 in
theorem s9 : lower p8 24576375 4 := by
  exact mapRule move2 closedp7 (by decide) (by decide) r8
set_option maxRecDepth 4096 in
theorem s13 : lower p12 24576375 4 := by
  exact mapRule move2 closedp11 (by decide) (by decide) r12
set_option maxRecDepth 4096 in
theorem s15 : lower p14 24576375 4 := by
  exact mapRule move2 closedp13 (by decide) (by decide) r14
set_option maxRecDepth 4096 in
theorem s29 : lower p27 24576375 4 := by
  exact mapRule move2 closedp19 (by decide) (by decide) r20
set_option maxRecDepth 4096 in
theorem s30 : lower p28 24576375 4 := by
  exact mapRule move2 closedp20 (by decide) (by decide) r21
set_option maxRecDepth 4096 in
theorem s32 : lower p29 24576375 4 := by
  exact mapRule move2 closedp22 (by decide) (by decide) r23
set_option maxRecDepth 4096 in
theorem s33 : lower p30 24576375 4 := by
  exact mapRule move2 closedp23 (by decide) (by decide) r24
set_option maxRecDepth 4096 in
theorem s34 : lower p31 24576375 4 := by
  exact mapRule move2 closedp24 (by decide) (by decide) r25
set_option maxRecDepth 4096 in
theorem s35 : lower p32 24576375 4 := by
  exact mapRule move2 closedp25 (by decide) (by decide) r26
set_option maxRecDepth 4096 in
theorem s36 : lower p33 24576375 4 := by
  exact mapRule move2 closedp26 (by decide) (by decide) r27
set_option maxRecDepth 4096 in
theorem r38 : lower p35 24576375 5 := by
  apply branch [p0,p1,p3,p4,p5,p6,p7,p8,p10,p11,p12,p13,p14,p15,p16,p17,p19,p20,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34] (by decide) (by decide) (by decide)
  exact (consLower r0 (consLower s1 (consLower r3 (consLower s5 (consLower r6 (consLower s7 (consLower r8 (consLower s9 (consLower r11 (consLower r12 (consLower s13 (consLower r14 (consLower s15 (consLower r16 (consLower r17 (consLower r18 (consLower r20 (consLower r21 (consLower r23 (consLower r24 (consLower r25 (consLower r26 (consLower r27 (consLower s29 (consLower s30 (consLower s32 (consLower s33 (consLower s34 (consLower s35 (consLower s36 (consLower r37 (emptyLower 24576375 4))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r39 : lower p36 67447 6 := by
  exact oneRule (i:=2) (b:=false) closedp35 (by decide) (by decide) (by decide) (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r75 : lower p41 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp9 (by decide) (by decide) (by decide) (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r76 : lower p42 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp41 (by decide) (by decide) (by decide) (by decide) (by decide) r75
set_option maxRecDepth 4096 in
theorem r83 : lower p46 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r84 : lower p46 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r85 : lower p47 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p46 else p46) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp46
    · exact closedp46
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r83
    · exact r84
set_option maxRecDepth 4096 in
theorem r86 : lower p11 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r87 : lower p11 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r88 : lower p48 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p11 else p11) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp11
    · exact closedp11
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r86
    · exact r87
set_option maxRecDepth 4096 in
theorem s50 : lower p38 20906303 4 := by
  exact mapRule move3 closedp17 (by decide) (by decide) r18
set_option maxRecDepth 4096 in
theorem r92 : lower p50 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp38 (by decide) (by decide) (by decide) (by decide) (by decide) s50
set_option maxRecDepth 4096 in
theorem r94 : lower p52 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r95 : lower p52 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r96 : lower p53 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p52 else p52) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp52
    · exact closedp52
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r94
    · exact r95
set_option maxRecDepth 4096 in
theorem r97 : lower p54 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r101 : lower p57 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r102 : lower p57 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r103 : lower p58 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p57 else p57) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp57
    · exact closedp57
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r101
    · exact r102
set_option maxRecDepth 4096 in
theorem r107 : lower p60 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r108 : lower p60 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r109 : lower p61 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p60 else p60) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp60
    · exact closedp60
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r107
    · exact r108
set_option maxRecDepth 4096 in
theorem r110 : lower p62 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s111 : lower p62 1376277 3 := by
  exact mapRule move4 closedp46 (by decide) (by decide) r84
set_option maxRecDepth 4096 in
theorem r112 : lower p63 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p62 else p62) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp62
    · exact closedp62
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r110
    · exact s111
set_option maxRecDepth 4096 in
theorem r114 : lower p65 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r118 : lower p68 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r116 : lower p66 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s119 : lower p68 1376277 3 := by
  exact mapRule move4 closedp66 (by decide) (by decide) r116
set_option maxRecDepth 4096 in
theorem r120 : lower p69 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p68 else p68) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp68
    · exact closedp68
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r118
    · exact s119
set_option maxRecDepth 4096 in
theorem r121 : lower p70 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r122 : lower p70 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r123 : lower p71 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p70 else p70) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp70
    · exact closedp70
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r121
    · exact r122
set_option maxRecDepth 4096 in
theorem r124 : lower p72 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s125 : lower p72 1376277 3 := by
  exact mapRule move4 closedp11 (by decide) (by decide) r87
set_option maxRecDepth 4096 in
theorem r126 : lower p73 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p72 else p72) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp72
    · exact closedp72
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r124
    · exact s125
set_option maxRecDepth 4096 in
theorem r128 : lower p75 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r132 : lower p78 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r133 : lower p78 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r134 : lower p79 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p78 else p78) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp78
    · exact closedp78
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r132
    · exact r133
set_option maxRecDepth 4096 in
theorem r135 : lower p80 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r130 : lower p76 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s136 : lower p80 1376277 3 := by
  exact mapRule move4 closedp76 (by decide) (by decide) r130
set_option maxRecDepth 4096 in
theorem r137 : lower p81 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p80 else p80) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp80
    · exact closedp80
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r135
    · exact s136
set_option maxRecDepth 4096 in
theorem r138 : lower p82 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r139 : lower p82 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r140 : lower p83 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p82 else p82) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp82
    · exact closedp82
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r138
    · exact r139
set_option maxRecDepth 4096 in
theorem s158 : lower p41 24576375 5 := by
  exact mapRule move5 closedp41 (by decide) (by decide) r75
set_option maxRecDepth 4096 in
theorem r159 : lower p91 67447 5 := by
  exact mapRule (pos 2 false) closedp41 (by decide) (by decide) s158
set_option maxRecDepth 4096 in
theorem r160 : lower p92 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r161 : lower p92 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r162 : lower p46 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p92 else p92) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp92
    · exact closedp92
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r160
    · exact r161
set_option maxRecDepth 4096 in
theorem r163 : lower p93 67447 4 := by
  exact mapRule (pos 0 false) closedp46 (by decide) (by decide) r162
set_option maxRecDepth 4096 in
theorem r164 : lower p94 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r165 : lower p94 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r166 : lower p11 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p94 else p94) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp94
    · exact closedp94
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r164
    · exact r165
set_option maxRecDepth 4096 in
theorem r167 : lower p95 67447 4 := by
  exact mapRule (pos 0 false) closedp11 (by decide) (by decide) r166
set_option maxRecDepth 4096 in
theorem r175 : lower p100 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r188 : lower p105 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r189 : lower p105 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r190 : lower p60 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p105 else p105) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp105
    · exact closedp105
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r188
    · exact r189
set_option maxRecDepth 4096 in
theorem r191 : lower p106 67447 4 := by
  exact mapRule (pos 0 false) closedp60 (by decide) (by decide) r190
set_option maxRecDepth 4096 in
theorem r192 : lower p53 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r193 : lower p107 67447 4 := by
  exact oneRule (i:=0) (b:=true) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r195 : lower p109 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r196 : lower p110 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r176 : lower p52 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r197 : lower p66 20906303 4 := by
  exact oneRule (i:=0) (b:=false) closedp52 (by decide) (by decide) (by decide) (by decide) (by decide) r176
set_option maxRecDepth 4096 in
theorem r199 : lower p112 67447 4 := by
  exact mapRule (pos 0 false) closedp66 (by decide) (by decide) r197
set_option maxRecDepth 4096 in
theorem r200 : lower p113 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r201 : lower p113 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r202 : lower p68 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p113 else p113) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp113
    · exact closedp113
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r200
    · exact r201
set_option maxRecDepth 4096 in
theorem r203 : lower p114 67447 4 := by
  exact mapRule (pos 0 false) closedp68 (by decide) (by decide) r202
set_option maxRecDepth 4096 in
theorem r204 : lower p115 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r205 : lower p115 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r206 : lower p70 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p115 else p115) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp115
    · exact closedp115
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r204
    · exact r205
set_option maxRecDepth 4096 in
theorem r207 : lower p116 67447 4 := by
  exact mapRule (pos 0 false) closedp70 (by decide) (by decide) r206
set_option maxRecDepth 4096 in
theorem r211 : lower p119 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r212 : lower p120 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r278 : lower p161 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r216 : lower p123 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r217 : lower p123 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r218 : lower p78 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p123 else p123) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp123
    · exact closedp123
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r216
    · exact r217
set_option maxRecDepth 4096 in
theorem r219 : lower p124 67447 4 := by
  exact mapRule (pos 0 false) closedp78 (by decide) (by decide) r218
set_option maxRecDepth 4096 in
theorem r220 : lower p125 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r221 : lower p125 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r222 : lower p80 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p125 else p125) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp125
    · exact closedp125
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r220
    · exact r221
set_option maxRecDepth 4096 in
theorem r223 : lower p126 67447 4 := by
  exact mapRule (pos 0 false) closedp80 (by decide) (by decide) r222
set_option maxRecDepth 4096 in
theorem r224 : lower p127 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r225 : lower p127 117901063 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r226 : lower p82 20906303 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p127 else p127) (u:=fun b => if b then 117901063 else 387389207)
  · intro b; cases b
    · exact closedp127
    · exact closedp127
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r224
    · exact r225
set_option maxRecDepth 4096 in
theorem r227 : lower p128 67447 4 := by
  exact mapRule (pos 0 false) closedp82 (by decide) (by decide) r226
set_option maxRecDepth 4096 in
theorem s248 : lower p138 24576375 4 := by
  exact mapRule move5 closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r249 : lower p139 67447 4 := by
  exact mapRule (pos 2 false) closedp138 (by decide) (by decide) s248
set_option maxRecDepth 4096 in
theorem r260 : lower p145 20906303 4 := by
  exact oneRule (i:=0) (b:=false) closedp52 (by decide) (by decide) (by decide) (by decide) (by decide) r176
set_option maxRecDepth 4096 in
theorem r261 : lower p146 67447 4 := by
  exact mapRule (pos 0 false) closedp145 (by decide) (by decide) r260
set_option maxRecDepth 4096 in
theorem r281 : lower p164 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r282 : lower p165 67447 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem s171 : lower p96 67447 4 := by
  exact mapRule move6 closedp95 (by decide) (by decide) r167
set_option maxRecDepth 4096 in
theorem s172 : lower p97 67447 4 := by
  exact mapRule move7 closedp93 (by decide) (by decide) r163
set_option maxRecDepth 4096 in
theorem s173 : lower p98 67447 4 := by
  exact mapRule move7 closedp95 (by decide) (by decide) r167
set_option maxRecDepth 4096 in
theorem s174 : lower p99 67447 4 := by
  exact mapRule move8 closedp95 (by decide) (by decide) r167
set_option maxRecDepth 4096 in
theorem s178 : lower p101 67447 4 := by
  exact mapRule move9 closedp100 (by decide) (by decide) r175
set_option maxRecDepth 4096 in
theorem s179 : lower p102 67447 4 := by
  exact mapRule move7 closedp106 (by decide) (by decide) r191
set_option maxRecDepth 4096 in
theorem s183 : lower p103 67447 4 := by
  exact mapRule move7 closedp100 (by decide) (by decide) r175
set_option maxRecDepth 4096 in
theorem s187 : lower p104 67447 4 := by
  exact mapRule move10 closedp100 (by decide) (by decide) r175
set_option maxRecDepth 4096 in
theorem s194 : lower p108 67447 4 := by
  exact mapRule move9 closedp109 (by decide) (by decide) r195
set_option maxRecDepth 4096 in
theorem s198 : lower p111 67447 4 := by
  exact mapRule move9 closedp110 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s209 : lower p117 67447 4 := by
  exact mapRule move10 closedp109 (by decide) (by decide) r195
set_option maxRecDepth 4096 in
theorem s210 : lower p118 67447 4 := by
  exact mapRule move9 closedp119 (by decide) (by decide) r211
set_option maxRecDepth 4096 in
theorem s214 : lower p121 67447 4 := by
  exact mapRule move9 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s215 : lower p122 67447 4 := by
  exact mapRule move10 closedp161 (by decide) (by decide) r278
set_option maxRecDepth 4096 in
theorem s229 : lower p129 67447 4 := by
  exact mapRule move7 closedp109 (by decide) (by decide) r195
set_option maxRecDepth 4096 in
theorem s230 : lower p130 67447 4 := by
  exact mapRule move11 closedp119 (by decide) (by decide) r211
set_option maxRecDepth 4096 in
theorem s231 : lower p131 67447 4 := by
  exact mapRule move6 closedp119 (by decide) (by decide) r211
set_option maxRecDepth 4096 in
theorem s232 : lower p132 67447 4 := by
  exact mapRule move6 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s234 : lower p133 67447 4 := by
  exact mapRule move11 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s235 : lower p134 67447 4 := by
  exact mapRule move7 closedp161 (by decide) (by decide) r278
set_option maxRecDepth 4096 in
theorem s239 : lower p135 67447 4 := by
  exact mapRule move6 closedp124 (by decide) (by decide) r219
set_option maxRecDepth 4096 in
theorem s243 : lower p136 67447 4 := by
  exact mapRule move6 closedp126 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s247 : lower p137 67447 4 := by
  exact mapRule move6 closedp128 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s251 : lower p140 67447 4 := by
  exact mapRule move7 closedp110 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s253 : lower p141 67447 4 := by
  exact mapRule move10 closedp110 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s255 : lower p142 67447 4 := by
  exact mapRule move7 closedp112 (by decide) (by decide) r199
set_option maxRecDepth 4096 in
theorem s257 : lower p143 67447 4 := by
  exact mapRule move7 closedp114 (by decide) (by decide) r203
set_option maxRecDepth 4096 in
theorem s259 : lower p144 67447 4 := by
  exact mapRule move7 closedp116 (by decide) (by decide) r207
set_option maxRecDepth 4096 in
theorem s263 : lower p147 67447 4 := by
  exact mapRule move10 closedp164 (by decide) (by decide) r281
set_option maxRecDepth 4096 in
theorem s265 : lower p148 67447 4 := by
  exact mapRule move7 closedp164 (by decide) (by decide) r281
set_option maxRecDepth 4096 in
theorem s266 : lower p149 67447 4 := by
  exact mapRule move7 closedp124 (by decide) (by decide) r219
set_option maxRecDepth 4096 in
theorem s267 : lower p150 67447 4 := by
  exact mapRule move7 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s268 : lower p151 67447 4 := by
  exact mapRule move10 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s269 : lower p152 67447 4 := by
  exact mapRule move9 closedp161 (by decide) (by decide) r278
set_option maxRecDepth 4096 in
theorem s270 : lower p153 67447 4 := by
  exact mapRule move7 closedp126 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s271 : lower p154 67447 4 := by
  exact mapRule move7 closedp128 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s272 : lower p155 67447 4 := by
  exact mapRule move9 closedp164 (by decide) (by decide) r281
set_option maxRecDepth 4096 in
theorem s273 : lower p156 67447 4 := by
  exact mapRule move9 closedp165 (by decide) (by decide) r282
set_option maxRecDepth 4096 in
theorem s274 : lower p157 67447 4 := by
  exact mapRule move11 closedp165 (by decide) (by decide) r282
set_option maxRecDepth 4096 in
theorem s275 : lower p158 67447 4 := by
  exact mapRule move8 closedp124 (by decide) (by decide) r219
set_option maxRecDepth 4096 in
theorem s276 : lower p159 67447 4 := by
  exact mapRule move8 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s277 : lower p160 67447 4 := by
  exact mapRule move12 closedp120 (by decide) (by decide) r212
set_option maxRecDepth 4096 in
theorem s279 : lower p162 67447 4 := by
  exact mapRule move8 closedp126 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s280 : lower p163 67447 4 := by
  exact mapRule move8 closedp128 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s283 : lower p166 67447 4 := by
  exact mapRule move6 closedp165 (by decide) (by decide) r282
set_option maxRecDepth 4096 in
theorem s284 : lower p167 67447 4 := by
  exact mapRule move7 closedp139 (by decide) (by decide) r249
set_option maxRecDepth 4096 in
theorem r285 : lower p168 67447 5 := by
  apply branch [p93,p95,p96,p97,p98,p99,p100,p101,p102,p103,p104,p106,p107,p108,p109,p110,p111,p112,p114,p116,p117,p118,p119,p120,p121,p122,p124,p126,p128,p129,p130,p131,p132,p133,p134,p135,p136,p137,p139,p140,p141,p142,p143,p144,p146,p147,p148,p149,p150,p151,p152,p153,p154,p155,p156,p157,p158,p159,p160,p161,p162,p163,p164,p165,p166,p167] (by decide) (by decide) (by decide)
  exact (consLower r163 (consLower r167 (consLower s171 (consLower s172 (consLower s173 (consLower s174 (consLower r175 (consLower s178 (consLower s179 (consLower s183 (consLower s187 (consLower r191 (consLower r193 (consLower s194 (consLower r195 (consLower r196 (consLower s198 (consLower r199 (consLower r203 (consLower r207 (consLower s209 (consLower s210 (consLower r211 (consLower r212 (consLower s214 (consLower s215 (consLower r219 (consLower r223 (consLower r227 (consLower s229 (consLower s230 (consLower s231 (consLower s232 (consLower s234 (consLower s235 (consLower s239 (consLower s243 (consLower s247 (consLower r249 (consLower s251 (consLower s253 (consLower s255 (consLower s257 (consLower s259 (consLower r261 (consLower s263 (consLower s265 (consLower s266 (consLower s267 (consLower s268 (consLower s269 (consLower s270 (consLower s271 (consLower s272 (consLower s273 (consLower s274 (consLower s275 (consLower s276 (consLower s277 (consLower r278 (consLower s279 (consLower s280 (consLower r281 (consLower r282 (consLower s283 (consLower s284 (emptyLower 67447 4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r286 : lower p169 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r287 : lower p170 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s288 : lower p170 1376277 3 := by
  exact mapRule move4 closedp57 (by decide) (by decide) r102
set_option maxRecDepth 4096 in
theorem r289 : lower p171 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p170 else p170) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp170
    · exact closedp170
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r287
    · exact s288
set_option maxRecDepth 4096 in
theorem r293 : lower p173 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s294 : lower p173 1376277 3 := by
  exact mapRule move4 closedp60 (by decide) (by decide) r108
set_option maxRecDepth 4096 in
theorem r295 : lower p174 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p173 else p173) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp173
    · exact closedp173
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r293
    · exact s294
set_option maxRecDepth 4096 in
theorem r296 : lower p175 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r99 : lower p55 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s297 : lower p175 1376277 3 := by
  exact mapRule move4 closedp55 (by decide) (by decide) r99
set_option maxRecDepth 4096 in
theorem r298 : lower p176 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p175 else p175) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp175
    · exact closedp175
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r296
    · exact s297
set_option maxRecDepth 4096 in
theorem r316 : lower p186 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r317 : lower p187 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r318 : lower p188 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem r320 : lower p190 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem s91 : lower p49 67447 5 := by
  exact mapRule move6 closedp48 (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s93 : lower p51 67447 5 := by
  exact mapRule move9 closedp50 (by decide) (by decide) r92
set_option maxRecDepth 4096 in
theorem s100 : lower p56 67447 5 := by
  exact mapRule move9 closedp54 (by decide) (by decide) r97
set_option maxRecDepth 4096 in
theorem s106 : lower p59 67447 5 := by
  exact mapRule move6 closedp58 (by decide) (by decide) r103
set_option maxRecDepth 4096 in
theorem s113 : lower p64 67447 5 := by
  exact mapRule move9 closedp63 (by decide) (by decide) r112
set_option maxRecDepth 4096 in
theorem s117 : lower p67 67447 5 := by
  exact mapRule move9 closedp65 (by decide) (by decide) r114
set_option maxRecDepth 4096 in
theorem s127 : lower p74 67447 5 := by
  exact mapRule move9 closedp73 (by decide) (by decide) r126
set_option maxRecDepth 4096 in
theorem s131 : lower p77 67447 5 := by
  exact mapRule move9 closedp75 (by decide) (by decide) r128
set_option maxRecDepth 4096 in
theorem s143 : lower p84 67447 5 := by
  exact mapRule move6 closedp73 (by decide) (by decide) r126
set_option maxRecDepth 4096 in
theorem s144 : lower p85 67447 5 := by
  exact mapRule move11 closedp73 (by decide) (by decide) r126
set_option maxRecDepth 4096 in
theorem s145 : lower p86 67447 5 := by
  exact mapRule move6 closedp75 (by decide) (by decide) r128
set_option maxRecDepth 4096 in
theorem s148 : lower p87 67447 5 := by
  exact mapRule move11 closedp75 (by decide) (by decide) r128
set_option maxRecDepth 4096 in
theorem s151 : lower p88 67447 5 := by
  exact mapRule move6 closedp79 (by decide) (by decide) r134
set_option maxRecDepth 4096 in
theorem s154 : lower p89 67447 5 := by
  exact mapRule move6 closedp81 (by decide) (by decide) r137
set_option maxRecDepth 4096 in
theorem s157 : lower p90 67447 5 := by
  exact mapRule move6 closedp83 (by decide) (by decide) r140
set_option maxRecDepth 4096 in
theorem s292 : lower p172 67447 5 := by
  exact mapRule move6 closedp171 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s301 : lower p177 67447 5 := by
  exact mapRule move9 closedp186 (by decide) (by decide) r316
set_option maxRecDepth 4096 in
theorem s304 : lower p178 67447 5 := by
  exact mapRule move9 closedp187 (by decide) (by decide) r317
set_option maxRecDepth 4096 in
theorem s307 : lower p179 67447 5 := by
  exact mapRule move9 closedp188 (by decide) (by decide) r318
set_option maxRecDepth 4096 in
theorem s310 : lower p180 67447 5 := by
  exact mapRule move11 closedp188 (by decide) (by decide) r318
set_option maxRecDepth 4096 in
theorem s311 : lower p181 67447 5 := by
  exact mapRule move9 closedp169 (by decide) (by decide) r286
set_option maxRecDepth 4096 in
theorem s312 : lower p182 67447 5 := by
  exact mapRule move9 closedp171 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s313 : lower p183 67447 5 := by
  exact mapRule move11 closedp171 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s314 : lower p184 67447 5 := by
  exact mapRule move9 closedp174 (by decide) (by decide) r295
set_option maxRecDepth 4096 in
theorem s315 : lower p185 67447 5 := by
  exact mapRule move9 closedp176 (by decide) (by decide) r298
set_option maxRecDepth 4096 in
theorem s319 : lower p189 67447 5 := by
  exact mapRule move6 closedp188 (by decide) (by decide) r318
set_option maxRecDepth 4096 in
theorem r321 : lower p191 67447 6 := by
  apply branch [p47,p48,p49,p50,p51,p54,p56,p58,p59,p61,p63,p64,p65,p67,p69,p71,p73,p74,p75,p77,p79,p81,p83,p84,p85,p86,p87,p88,p89,p90,p91,p168,p169,p171,p172,p174,p176,p177,p178,p179,p180,p181,p182,p183,p184,p185,p186,p187,p188,p189,p190] (by decide) (by decide) (by decide)
  exact (consLower r85 (consLower r88 (consLower s91 (consLower r92 (consLower s93 (consLower r97 (consLower s100 (consLower r103 (consLower s106 (consLower r109 (consLower r112 (consLower s113 (consLower r114 (consLower s117 (consLower r120 (consLower r123 (consLower r126 (consLower s127 (consLower r128 (consLower s131 (consLower r134 (consLower r137 (consLower r140 (consLower s143 (consLower s144 (consLower s145 (consLower s148 (consLower s151 (consLower s154 (consLower s157 (consLower r159 (consLower r285 (consLower r286 (consLower r289 (consLower s292 (consLower r295 (consLower r298 (consLower s301 (consLower s304 (consLower s307 (consLower s310 (consLower s311 (consLower s312 (consLower s313 (consLower s314 (consLower s315 (consLower r316 (consLower r317 (consLower r318 (consLower s319 (consLower r320 (emptyLower 67447 5))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r322 : lower p192 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r323 : lower p192 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r324 : lower p193 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p192 else p192) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp192
    · exact closedp192
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r322
    · exact r323
set_option maxRecDepth 4096 in
theorem r325 : lower p12 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r326 : lower p12 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r327 : lower p194 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p12 else p12) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp12
    · exact closedp12
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r325
    · exact r326
set_option maxRecDepth 4096 in
theorem r328 : lower p195 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r329 : lower p195 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r330 : lower p196 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p195 else p195) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp195
    · exact closedp195
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r328
    · exact r329
set_option maxRecDepth 4096 in
theorem r338 : lower p203 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r339 : lower p203 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r340 : lower p204 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p203 else p203) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp203
    · exact closedp203
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r338
    · exact r339
set_option maxRecDepth 4096 in
theorem r335 : lower p201 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r336 : lower p201 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r337 : lower p202 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p201 else p201) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp201
    · exact closedp201
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r335
    · exact r336
set_option maxRecDepth 4096 in
theorem r344 : lower p206 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r345 : lower p206 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r346 : lower p207 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p206 else p206) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp206
    · exact closedp206
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r344
    · exact r345
set_option maxRecDepth 4096 in
theorem r347 : lower p208 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r348 : lower p208 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r349 : lower p209 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p208 else p208) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp208
    · exact closedp208
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r347
    · exact r348
set_option maxRecDepth 4096 in
theorem r354 : lower p212 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r355 : lower p212 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r356 : lower p213 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p212 else p212) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp212
    · exact closedp212
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r354
    · exact r355
set_option maxRecDepth 4096 in
theorem r357 : lower p214 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r358 : lower p214 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r359 : lower p215 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p214 else p214) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp214
    · exact closedp214
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r357
    · exact r358
set_option maxRecDepth 4096 in
theorem r360 : lower p216 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r361 : lower p216 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r362 : lower p217 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p216 else p216) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp216
    · exact closedp216
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r360
    · exact r361
set_option maxRecDepth 4096 in
theorem r779 : lower p336 67447 5 := by
  exact mapRule (pos 0 false) closedp41 (by decide) (by decide) r75
set_option maxRecDepth 4096 in
theorem r494 : lower p315 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r495 : lower p315 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r496 : lower p316 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p315 else p315) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp315
    · exact closedp315
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r494
    · exact r495
set_option maxRecDepth 4096 in
theorem r366 : lower p220 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r367 : lower p220 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r368 : lower p221 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p220 else p220) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp220
    · exact closedp220
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r366
    · exact r367
set_option maxRecDepth 4096 in
theorem r369 : lower p222 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r370 : lower p222 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r371 : lower p223 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p222 else p222) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp222
    · exact closedp222
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r369
    · exact r370
set_option maxRecDepth 4096 in
theorem r372 : lower p224 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r373 : lower p224 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r374 : lower p225 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p224 else p224) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp224
    · exact closedp224
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r372
    · exact r373
set_option maxRecDepth 4096 in
theorem r375 : lower p226 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r376 : lower p226 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r377 : lower p227 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p226 else p226) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp226
    · exact closedp226
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r375
    · exact r376
set_option maxRecDepth 4096 in
theorem r380 : lower p192 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r381 : lower p229 67447 4 := by
  exact mapRule (pos 0 false) closedp192 (by decide) (by decide) r380
set_option maxRecDepth 4096 in
theorem r382 : lower p230 67447 4 := by
  exact oneRule (i:=0) (b:=true) closedp12 (by decide) (by decide) (by decide) (by decide) (by decide) r326
set_option maxRecDepth 4096 in
theorem r333 : lower p199 20906303 4 := by
  exact mapRule (pos 0 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r388 : lower p235 67447 4 := by
  exact mapRule (pos 0 false) closedp199 (by decide) (by decide) r333
set_option maxRecDepth 4096 in
theorem r391 : lower p203 20906303 4 := by
  exact mapRule (pos 0 false) closedp2 (by decide) (by decide) r2
set_option maxRecDepth 4096 in
theorem r393 : lower p238 67447 4 := by
  exact mapRule (pos 0 false) closedp203 (by decide) (by decide) r391
set_option maxRecDepth 4096 in
theorem r398 : lower p199 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r399 : lower p241 67447 4 := by
  exact oneRule (i:=0) (b:=true) closedp199 (by decide) (by decide) (by decide) (by decide) (by decide) r398
set_option maxRecDepth 4096 in
theorem r400 : lower p242 67447 4 := by
  exact oneRule (i:=0) (b:=true) closedp208 (by decide) (by decide) (by decide) (by decide) (by decide) r348
set_option maxRecDepth 4096 in
theorem r208 : lower p72 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r402 : lower p244 67447 4 := by
  exact mapRule (pos 0 false) closedp72 (by decide) (by decide) r208
set_option maxRecDepth 4096 in
theorem r404 : lower p246 67447 4 := by
  exact mapRule (pos 0 false) closedp199 (by decide) (by decide) r333
set_option maxRecDepth 4096 in
theorem r405 : lower p212 20906303 4 := by
  exact mapRule (pos 0 false) closedp18 (by decide) (by decide) s19
set_option maxRecDepth 4096 in
theorem r407 : lower p248 67447 4 := by
  exact mapRule (pos 0 false) closedp212 (by decide) (by decide) r405
set_option maxRecDepth 4096 in
theorem r408 : lower p214 20906303 4 := by
  exact mapRule (pos 0 false) closedp21 (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r409 : lower p249 67447 4 := by
  exact mapRule (pos 0 false) closedp214 (by decide) (by decide) r408
set_option maxRecDepth 4096 in
theorem r410 : lower p250 67447 4 := by
  exact oneRule (i:=0) (b:=true) closedp216 (by decide) (by decide) (by decide) (by decide) (by decide) r361
set_option maxRecDepth 4096 in
theorem r411 : lower p251 67447 4 := by
  exact mapRule (pos 0 false) closedp199 (by decide) (by decide) r333
set_option maxRecDepth 4096 in
theorem r412 : lower p252 67447 4 := by
  exact mapRule (pos 0 false) closedp199 (by decide) (by decide) r333
set_option maxRecDepth 4096 in
theorem r413 : lower p220 20906303 4 := by
  exact mapRule (pos 0 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r414 : lower p253 67447 4 := by
  exact mapRule (pos 0 false) closedp220 (by decide) (by decide) r413
set_option maxRecDepth 4096 in
theorem r415 : lower p222 20906303 4 := by
  exact mapRule (pos 0 false) closedp18 (by decide) (by decide) s19
set_option maxRecDepth 4096 in
theorem r416 : lower p254 67447 4 := by
  exact mapRule (pos 0 false) closedp222 (by decide) (by decide) r415
set_option maxRecDepth 4096 in
theorem r417 : lower p255 67447 4 := by
  exact mapRule (pos 0 false) closedp222 (by decide) (by decide) r415
set_option maxRecDepth 4096 in
theorem r418 : lower p224 20906303 4 := by
  exact mapRule (pos 0 false) closedp21 (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r419 : lower p256 67447 4 := by
  exact mapRule (pos 0 false) closedp224 (by decide) (by decide) r418
set_option maxRecDepth 4096 in
theorem r420 : lower p226 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r421 : lower p257 67447 4 := by
  exact mapRule (pos 0 false) closedp226 (by decide) (by decide) r420
set_option maxRecDepth 4096 in
theorem r434 : lower p265 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r435 : lower p266 67447 4 := by
  exact mapRule (pos 0 false) closedp265 (by decide) (by decide) r434
set_option maxRecDepth 4096 in
theorem s436 : lower p267 20906303 4 := by
  exact mapRule move13 closedp265 (by decide) (by decide) r434
set_option maxRecDepth 4096 in
theorem r437 : lower p268 67447 4 := by
  exact mapRule (pos 1 false) closedp267 (by decide) (by decide) s436
set_option maxRecDepth 4096 in
theorem s445 : lower p53 24576375 4 := by
  exact mapRule move5 closedp199 (by decide) (by decide) r333
set_option maxRecDepth 4096 in
theorem r446 : lower p276 67447 4 := by
  exact mapRule (pos 2 false) closedp53 (by decide) (by decide) s445
set_option maxRecDepth 4096 in
theorem r458 : lower p284 20906303 4 := by
  exact mapRule (pos 0 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r459 : lower p285 67447 4 := by
  exact mapRule (pos 0 false) closedp284 (by decide) (by decide) r458
set_option maxRecDepth 4096 in
theorem r460 : lower p286 20906303 4 := by
  exact mapRule (pos 0 false) closedp9 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r462 : lower p288 67447 4 := by
  exact mapRule (pos 0 false) closedp286 (by decide) (by decide) r460
set_option maxRecDepth 4096 in
theorem s384 : lower p231 67447 4 := by
  exact mapRule move11 closedp229 (by decide) (by decide) r381
set_option maxRecDepth 4096 in
theorem s385 : lower p232 67447 4 := by
  exact mapRule move11 closedp230 (by decide) (by decide) r382
set_option maxRecDepth 4096 in
theorem s386 : lower p233 67447 4 := by
  exact mapRule move7 closedp230 (by decide) (by decide) r382
set_option maxRecDepth 4096 in
theorem s387 : lower p234 67447 4 := by
  exact mapRule move12 closedp230 (by decide) (by decide) r382
set_option maxRecDepth 4096 in
theorem s390 : lower p236 67447 4 := by
  exact mapRule move11 closedp235 (by decide) (by decide) r388
set_option maxRecDepth 4096 in
theorem s392 : lower p237 67447 4 := by
  exact mapRule move7 closedp235 (by decide) (by decide) r388
set_option maxRecDepth 4096 in
theorem s395 : lower p239 67447 4 := by
  exact mapRule move12 closedp235 (by decide) (by decide) r388
set_option maxRecDepth 4096 in
theorem s397 : lower p240 67447 4 := by
  exact mapRule move11 closedp238 (by decide) (by decide) r393
set_option maxRecDepth 4096 in
theorem s401 : lower p243 67447 4 := by
  exact mapRule move11 closedp242 (by decide) (by decide) r400
set_option maxRecDepth 4096 in
theorem s403 : lower p245 67447 4 := by
  exact mapRule move7 closedp242 (by decide) (by decide) r400
set_option maxRecDepth 4096 in
theorem s406 : lower p247 67447 4 := by
  exact mapRule move7 closedp246 (by decide) (by decide) r404
set_option maxRecDepth 4096 in
theorem s422 : lower p258 67447 4 := by
  exact mapRule move12 closedp242 (by decide) (by decide) r400
set_option maxRecDepth 4096 in
theorem s423 : lower p259 67447 4 := by
  exact mapRule move11 closedp251 (by decide) (by decide) r411
set_option maxRecDepth 4096 in
theorem s425 : lower p260 67447 4 := by
  exact mapRule move11 closedp246 (by decide) (by decide) r404
set_option maxRecDepth 4096 in
theorem s427 : lower p261 67447 4 := by
  exact mapRule move12 closedp246 (by decide) (by decide) r404
set_option maxRecDepth 4096 in
theorem s429 : lower p262 67447 4 := by
  exact mapRule move11 closedp248 (by decide) (by decide) r407
set_option maxRecDepth 4096 in
theorem s431 : lower p263 67447 4 := by
  exact mapRule move11 closedp249 (by decide) (by decide) r409
set_option maxRecDepth 4096 in
theorem s433 : lower p264 67447 4 := by
  exact mapRule move11 closedp250 (by decide) (by decide) r410
set_option maxRecDepth 4096 in
theorem s438 : lower p269 67447 4 := by
  exact mapRule move11 closedp253 (by decide) (by decide) r414
set_option maxRecDepth 4096 in
theorem s439 : lower p270 67447 4 := by
  exact mapRule move11 closedp252 (by decide) (by decide) r412
set_option maxRecDepth 4096 in
theorem s440 : lower p271 67447 4 := by
  exact mapRule move11 closedp254 (by decide) (by decide) r416
set_option maxRecDepth 4096 in
theorem s441 : lower p272 67447 4 := by
  exact mapRule move11 closedp255 (by decide) (by decide) r417
set_option maxRecDepth 4096 in
theorem s442 : lower p273 67447 4 := by
  exact mapRule move11 closedp256 (by decide) (by decide) r419
set_option maxRecDepth 4096 in
theorem s443 : lower p274 67447 4 := by
  exact mapRule move11 closedp257 (by decide) (by decide) r421
set_option maxRecDepth 4096 in
theorem s444 : lower p275 67447 4 := by
  exact mapRule move11 closedp268 (by decide) (by decide) r437
set_option maxRecDepth 4096 in
theorem s447 : lower p277 67447 4 := by
  exact mapRule move7 closedp244 (by decide) (by decide) r402
set_option maxRecDepth 4096 in
theorem s448 : lower p278 67447 4 := by
  exact mapRule move7 closedp254 (by decide) (by decide) r416
set_option maxRecDepth 4096 in
theorem s450 : lower p279 67447 4 := by
  exact mapRule move7 closedp252 (by decide) (by decide) r412
set_option maxRecDepth 4096 in
theorem s451 : lower p280 67447 4 := by
  exact mapRule move7 closedp255 (by decide) (by decide) r417
set_option maxRecDepth 4096 in
theorem s453 : lower p281 67447 4 := by
  exact mapRule move7 closedp253 (by decide) (by decide) r414
set_option maxRecDepth 4096 in
theorem s455 : lower p282 67447 4 := by
  exact mapRule move7 closedp256 (by decide) (by decide) r419
set_option maxRecDepth 4096 in
theorem s457 : lower p283 67447 4 := by
  exact mapRule move7 closedp257 (by decide) (by decide) r421
set_option maxRecDepth 4096 in
theorem s461 : lower p287 67447 4 := by
  exact mapRule move7 closedp268 (by decide) (by decide) r437
set_option maxRecDepth 4096 in
theorem s463 : lower p289 67447 4 := by
  exact mapRule move12 closedp254 (by decide) (by decide) r416
set_option maxRecDepth 4096 in
theorem s464 : lower p290 67447 4 := by
  exact mapRule move12 closedp253 (by decide) (by decide) r414
set_option maxRecDepth 4096 in
theorem s465 : lower p291 67447 4 := by
  exact mapRule move12 closedp252 (by decide) (by decide) r412
set_option maxRecDepth 4096 in
theorem s466 : lower p292 67447 4 := by
  exact mapRule move12 closedp255 (by decide) (by decide) r417
set_option maxRecDepth 4096 in
theorem s467 : lower p293 67447 4 := by
  exact mapRule move12 closedp256 (by decide) (by decide) r419
set_option maxRecDepth 4096 in
theorem s468 : lower p294 67447 4 := by
  exact mapRule move12 closedp257 (by decide) (by decide) r421
set_option maxRecDepth 4096 in
theorem s469 : lower p295 67447 4 := by
  exact mapRule move12 closedp268 (by decide) (by decide) r437
set_option maxRecDepth 4096 in
theorem s470 : lower p296 67447 4 := by
  exact mapRule move11 closedp288 (by decide) (by decide) r462
set_option maxRecDepth 4096 in
theorem s471 : lower p297 67447 4 := by
  exact mapRule move11 closedp285 (by decide) (by decide) r459
set_option maxRecDepth 4096 in
theorem s472 : lower p298 67447 4 := by
  exact mapRule move7 closedp276 (by decide) (by decide) r446
set_option maxRecDepth 4096 in
theorem r473 : lower p299 67447 5 := by
  apply branch [p229,p230,p231,p232,p233,p234,p235,p236,p237,p238,p239,p240,p241,p242,p243,p244,p245,p246,p247,p248,p249,p250,p251,p252,p253,p254,p255,p256,p257,p258,p259,p260,p261,p262,p263,p264,p266,p268,p269,p270,p271,p272,p273,p274,p275,p276,p277,p278,p279,p280,p281,p282,p283,p285,p287,p288,p289,p290,p291,p292,p293,p294,p295,p296,p297,p298] (by decide) (by decide) (by decide)
  exact (consLower r381 (consLower r382 (consLower s384 (consLower s385 (consLower s386 (consLower s387 (consLower r388 (consLower s390 (consLower s392 (consLower r393 (consLower s395 (consLower s397 (consLower r399 (consLower r400 (consLower s401 (consLower r402 (consLower s403 (consLower r404 (consLower s406 (consLower r407 (consLower r409 (consLower r410 (consLower r411 (consLower r412 (consLower r414 (consLower r416 (consLower r417 (consLower r419 (consLower r421 (consLower s422 (consLower s423 (consLower s425 (consLower s427 (consLower s429 (consLower s431 (consLower s433 (consLower r435 (consLower r437 (consLower s438 (consLower s439 (consLower s440 (consLower s441 (consLower s442 (consLower s443 (consLower s444 (consLower r446 (consLower s447 (consLower s448 (consLower s450 (consLower s451 (consLower s453 (consLower s455 (consLower s457 (consLower r459 (consLower s461 (consLower r462 (consLower s463 (consLower s464 (consLower s465 (consLower s466 (consLower s467 (consLower s468 (consLower s469 (consLower s470 (consLower s471 (consLower s472 (emptyLower 67447 4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r621 : lower p333 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp9 (by decide) (by decide) (by decide) (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem s781 : lower p337 20906303 5 := by
  exact mapRule move13 closedp333 (by decide) (by decide) r621
set_option maxRecDepth 4096 in
theorem r782 : lower p338 67447 5 := by
  exact mapRule (pos 0 false) closedp337 (by decide) (by decide) s781
set_option maxRecDepth 4096 in
theorem r475 : lower p301 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r476 : lower p301 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r477 : lower p302 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p301 else p301) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp301
    · exact closedp301
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r475
    · exact r476
set_option maxRecDepth 4096 in
theorem r478 : lower p303 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r479 : lower p303 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r480 : lower p304 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p303 else p303) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp303
    · exact closedp303
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r478
    · exact r479
set_option maxRecDepth 4096 in
theorem r481 : lower p305 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r482 : lower p305 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r483 : lower p306 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p305 else p305) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp305
    · exact closedp305
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r481
    · exact r482
set_option maxRecDepth 4096 in
theorem r484 : lower p307 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r485 : lower p307 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r486 : lower p308 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p307 else p307) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp307
    · exact closedp307
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r484
    · exact r485
set_option maxRecDepth 4096 in
theorem r487 : lower p309 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r488 : lower p309 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r489 : lower p310 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p309 else p309) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp309
    · exact closedp309
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r487
    · exact r488
set_option maxRecDepth 4096 in
theorem r490 : lower p311 67447 5 := by
  exact oneRule (i:=0) (b:=false) closedp265 (by decide) (by decide) (by decide) (by decide) (by decide) r434
set_option maxRecDepth 4096 in
theorem r861 : lower p343 67447 5 := by
  exact mapRule (pos 0 false) closedp41 (by decide) (by decide) r75
set_option maxRecDepth 4096 in
theorem r506 : lower p284 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r507 : lower p284 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r508 : lower p320 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p284 else p284) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp284
    · exact closedp284
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r506
    · exact r507
set_option maxRecDepth 4096 in
theorem r509 : lower p286 20906303 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r510 : lower p286 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r511 : lower p321 67447 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p286 else p286) (u:=fun b => if b then 1376277 else 20906303)
  · intro b; cases b
    · exact closedp286
    · exact closedp286
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r509
    · exact r510
set_option maxRecDepth 4096 in
theorem r849 : lower p340 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp9 (by decide) (by decide) (by decide) (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem s852 : lower p341 20906303 5 := by
  exact mapRule move13 closedp340 (by decide) (by decide) r849
set_option maxRecDepth 4096 in
theorem r853 : lower p342 67447 5 := by
  exact mapRule (pos 0 false) closedp341 (by decide) (by decide) s852
set_option maxRecDepth 4096 in
theorem s331 : lower p197 67447 5 := by
  exact mapRule move7 closedp194 (by decide) (by decide) r327
set_option maxRecDepth 4096 in
theorem s332 : lower p198 67447 5 := by
  exact mapRule move7 closedp196 (by decide) (by decide) r330
set_option maxRecDepth 4096 in
theorem s334 : lower p200 67447 5 := by
  exact mapRule move7 closedp204 (by decide) (by decide) r340
set_option maxRecDepth 4096 in
theorem s343 : lower p205 67447 5 := by
  exact mapRule move7 closedp202 (by decide) (by decide) r337
set_option maxRecDepth 4096 in
theorem s352 : lower p210 67447 5 := by
  exact mapRule move7 closedp209 (by decide) (by decide) r349
set_option maxRecDepth 4096 in
theorem s353 : lower p211 67447 5 := by
  exact mapRule move7 closedp213 (by decide) (by decide) r356
set_option maxRecDepth 4096 in
theorem s364 : lower p218 67447 5 := by
  exact mapRule move10 closedp336 (by decide) (by decide) r779
set_option maxRecDepth 4096 in
theorem s365 : lower p219 67447 5 := by
  exact mapRule move7 closedp316 (by decide) (by decide) r496
set_option maxRecDepth 4096 in
theorem s379 : lower p228 67447 5 := by
  exact mapRule move9 closedp336 (by decide) (by decide) r779
set_option maxRecDepth 4096 in
theorem s474 : lower p300 67447 5 := by
  exact mapRule move9 closedp338 (by decide) (by decide) r782
set_option maxRecDepth 4096 in
theorem s491 : lower p312 67447 5 := by
  exact mapRule move10 closedp343 (by decide) (by decide) r861
set_option maxRecDepth 4096 in
theorem s492 : lower p313 67447 5 := by
  exact mapRule move7 closedp73 (by decide) (by decide) r126
set_option maxRecDepth 4096 in
theorem s493 : lower p314 67447 5 := by
  exact mapRule move7 closedp223 (by decide) (by decide) r371
set_option maxRecDepth 4096 in
theorem s499 : lower p317 67447 5 := by
  exact mapRule move7 closedp221 (by decide) (by decide) r368
set_option maxRecDepth 4096 in
theorem s502 : lower p318 67447 5 := by
  exact mapRule move7 closedp225 (by decide) (by decide) r374
set_option maxRecDepth 4096 in
theorem s505 : lower p319 67447 5 := by
  exact mapRule move7 closedp227 (by decide) (by decide) r377
set_option maxRecDepth 4096 in
theorem s512 : lower p322 67447 5 := by
  exact mapRule move7 closedp304 (by decide) (by decide) r480
set_option maxRecDepth 4096 in
theorem s542 : lower p323 67447 5 := by
  exact mapRule move10 closedp338 (by decide) (by decide) r782
set_option maxRecDepth 4096 in
theorem s571 : lower p324 67447 5 := by
  exact mapRule move7 closedp302 (by decide) (by decide) r477
set_option maxRecDepth 4096 in
theorem s572 : lower p325 67447 5 := by
  exact mapRule move7 closedp306 (by decide) (by decide) r483
set_option maxRecDepth 4096 in
theorem s600 : lower p326 67447 5 := by
  exact mapRule move7 closedp308 (by decide) (by decide) r486
set_option maxRecDepth 4096 in
theorem s601 : lower p327 67447 5 := by
  exact mapRule move7 closedp310 (by decide) (by decide) r489
set_option maxRecDepth 4096 in
theorem s602 : lower p328 67447 5 := by
  exact mapRule move7 closedp311 (by decide) (by decide) r490
set_option maxRecDepth 4096 in
theorem s603 : lower p329 67447 5 := by
  exact mapRule move7 closedp321 (by decide) (by decide) r511
set_option maxRecDepth 4096 in
theorem s604 : lower p330 67447 5 := by
  exact mapRule move9 closedp342 (by decide) (by decide) r853
set_option maxRecDepth 4096 in
theorem s605 : lower p331 67447 5 := by
  exact mapRule move9 closedp343 (by decide) (by decide) r861
set_option maxRecDepth 4096 in
theorem r606 : lower p332 67447 6 := by
  apply branch [p193,p194,p196,p197,p198,p200,p202,p204,p205,p207,p209,p73,p210,p211,p213,p215,p217,p218,p219,p221,p223,p225,p227,p228,p299,p300,p302,p304,p306,p308,p310,p311,p312,p313,p314,p316,p317,p318,p319,p320,p321,p322,p323,p324,p325,p326,p327,p328,p329,p330,p331] (by decide) (by decide) (by decide)
  exact (consLower r324 (consLower r327 (consLower r330 (consLower s331 (consLower s332 (consLower s334 (consLower r337 (consLower r340 (consLower s343 (consLower r346 (consLower r349 (consLower r126 (consLower s352 (consLower s353 (consLower r356 (consLower r359 (consLower r362 (consLower s364 (consLower s365 (consLower r368 (consLower r371 (consLower r374 (consLower r377 (consLower s379 (consLower r473 (consLower s474 (consLower r477 (consLower r480 (consLower r483 (consLower r486 (consLower r489 (consLower r490 (consLower s491 (consLower s492 (consLower s493 (consLower r496 (consLower s499 (consLower s502 (consLower s505 (consLower r508 (consLower r511 (consLower s512 (consLower s542 (consLower s571 (consLower s572 (consLower s600 (consLower s601 (consLower s602 (consLower s603 (consLower s604 (consLower s605 (emptyLower 67447 5))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r863 : lower p345 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp41 (by decide) (by decide) (by decide) (by decide) (by decide) r75
set_option maxRecDepth 4096 in
theorem r623 : lower p334 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp18 (by decide) (by decide) (by decide) (by decide) (by decide) s19
set_option maxRecDepth 4096 in
theorem r865 : lower p347 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp334 (by decide) (by decide) (by decide) (by decide) (by decide) r623
set_option maxRecDepth 4096 in
theorem r625 : lower p335 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp21 (by decide) (by decide) (by decide) (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r866 : lower p348 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp335 (by decide) (by decide) (by decide) (by decide) (by decide) r625
set_option maxRecDepth 4096 in
theorem r847 : lower p339 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp9 (by decide) (by decide) (by decide) (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem r1073 : lower p363 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp339 (by decide) (by decide) (by decide) (by decide) (by decide) r847
set_option maxRecDepth 4096 in
theorem r1019 : lower p357 67447 6 := by
  exact oneRule (i:=2) (b:=false) closedp41 (by decide) (by decide) (by decide) (by decide) (by decide) s158
set_option maxRecDepth 4096 in
theorem r1074 : lower p364 67447 6 := by
  exact oneRule (i:=0) (b:=false) closedp340 (by decide) (by decide) (by decide) (by decide) (by decide) r849
set_option maxRecDepth 4096 in
theorem s40 : lower p37 67447 6 := by
  exact mapRule move6 closedp36 (by decide) (by decide) r39
set_option maxRecDepth 4096 in
theorem s73 : lower p39 67447 6 := by
  exact mapRule move7 closedp36 (by decide) (by decide) r39
set_option maxRecDepth 4096 in
theorem s74 : lower p40 67447 6 := by
  exact mapRule move8 closedp36 (by decide) (by decide) r39
set_option maxRecDepth 4096 in
theorem s78 : lower p43 67447 6 := by
  exact mapRule move9 closedp42 (by decide) (by decide) r76
set_option maxRecDepth 4096 in
theorem s80 : lower p44 67447 6 := by
  exact mapRule move7 closedp42 (by decide) (by decide) r76
set_option maxRecDepth 4096 in
theorem s82 : lower p45 67447 6 := by
  exact mapRule move10 closedp42 (by decide) (by decide) r76
set_option maxRecDepth 4096 in
theorem s862 : lower p344 67447 6 := by
  exact mapRule move9 closedp332 (by decide) (by decide) r606
set_option maxRecDepth 4096 in
theorem s864 : lower p346 67447 6 := by
  exact mapRule move9 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s867 : lower p349 67447 6 := by
  exact mapRule move7 closedp363 (by decide) (by decide) r1073
set_option maxRecDepth 4096 in
theorem s965 : lower p350 67447 6 := by
  exact mapRule move6 closedp332 (by decide) (by decide) r606
set_option maxRecDepth 4096 in
theorem s1013 : lower p351 67447 6 := by
  exact mapRule move11 closedp332 (by decide) (by decide) r606
set_option maxRecDepth 4096 in
theorem s1014 : lower p352 67447 6 := by
  exact mapRule move6 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1015 : lower p353 67447 6 := by
  exact mapRule move11 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1016 : lower p354 67447 6 := by
  exact mapRule move6 closedp347 (by decide) (by decide) r865
set_option maxRecDepth 4096 in
theorem s1017 : lower p355 67447 6 := by
  exact mapRule move6 closedp348 (by decide) (by decide) r866
set_option maxRecDepth 4096 in
theorem s1018 : lower p356 67447 6 := by
  exact mapRule move10 closedp363 (by decide) (by decide) r1073
set_option maxRecDepth 4096 in
theorem s1068 : lower p358 67447 6 := by
  exact mapRule move7 closedp191 (by decide) (by decide) r321
set_option maxRecDepth 4096 in
theorem s1069 : lower p359 67447 6 := by
  exact mapRule move7 closedp347 (by decide) (by decide) r865
set_option maxRecDepth 4096 in
theorem s1070 : lower p360 67447 6 := by
  exact mapRule move7 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1071 : lower p361 67447 6 := by
  exact mapRule move10 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1072 : lower p362 67447 6 := by
  exact mapRule move7 closedp348 (by decide) (by decide) r866
set_option maxRecDepth 4096 in
theorem s1075 : lower p365 67447 6 := by
  exact mapRule move6 closedp364 (by decide) (by decide) r1074
set_option maxRecDepth 4096 in
theorem s1076 : lower p366 67447 6 := by
  exact mapRule move8 closedp347 (by decide) (by decide) r865
set_option maxRecDepth 4096 in
theorem s1077 : lower p367 67447 6 := by
  exact mapRule move8 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1078 : lower p368 67447 6 := by
  exact mapRule move12 closedp345 (by decide) (by decide) r863
set_option maxRecDepth 4096 in
theorem s1079 : lower p369 67447 6 := by
  exact mapRule move8 closedp348 (by decide) (by decide) r866
set_option maxRecDepth 4096 in
theorem s1080 : lower p370 67447 6 := by
  exact mapRule move9 closedp363 (by decide) (by decide) r1073
set_option maxRecDepth 4096 in
theorem s1081 : lower p371 67447 6 := by
  exact mapRule move9 closedp364 (by decide) (by decide) r1074
set_option maxRecDepth 4096 in
theorem s1082 : lower p372 67447 6 := by
  exact mapRule move11 closedp364 (by decide) (by decide) r1074
set_option maxRecDepth 4096 in
theorem s1083 : lower p373 67447 6 := by
  exact mapRule move7 closedp357 (by decide) (by decide) r1019
set_option maxRecDepth 4096 in
theorem r1084 : lower p374 67447 7 := by
  apply branch [p36,p37,p39,p40,p42,p43,p44,p45,p191,p332,p344,p345,p346,p347,p348,p349,p350,p351,p352,p353,p354,p355,p356,p357,p358,p359,p360,p361,p362,p363,p364,p365,p366,p367,p368,p369,p370,p371,p372,p373] (by decide) (by decide) (by decide)
  exact (consLower r39 (consLower s40 (consLower s73 (consLower s74 (consLower r76 (consLower s78 (consLower s80 (consLower s82 (consLower r321 (consLower r606 (consLower s862 (consLower r863 (consLower s864 (consLower r865 (consLower r866 (consLower s867 (consLower s965 (consLower s1013 (consLower s1014 (consLower s1015 (consLower s1016 (consLower s1017 (consLower s1018 (consLower r1019 (consLower s1068 (consLower s1069 (consLower s1070 (consLower s1071 (consLower s1072 (consLower r1073 (consLower r1074 (consLower s1075 (consLower s1076 (consLower s1077 (consLower s1078 (consLower s1079 (consLower s1080 (consLower s1081 (consLower s1082 (consLower s1083 (emptyLower 67447 6)))))))))))))))))))))))))))))))))))))))))

end BowtieOrbits

namespace BowtieReduction


open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_118935.FreeGateElim PEqualNP.Outside.L_meta_118935.FreeGateInputs PEqualNP.Outside.L_meta_118935.FreeGateCircuit
def pick (m : Nat) (i : Fin 8) := m.testBit i.val
theorem all5 (P : Input 5 → Prop) (h : ∀ a b c d e : Bool, P ![a,b,c,d,e]) : ∀ x, P x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact h _ _ _ _ _
theorem all8 (P : Input 8 → Prop) (h : ∀ a b c d e f g h : Bool, P ![a,b,c,d,e,f,g,h]) : ∀ x, P x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact h _ _ _ _ _ _ _ _
def f0 (x : Input 8) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f1 (x : Input 8) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f2 (x : Input 8) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6)
def f3 (x : Input 8) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6)
def bow (x : Input 5) : Bool := (x 0 && x 1) || (x 2 && x 3) || ((x 0 || x 1 || x 2 || x 3) && x 4)
def embed (y : Input 5) : Input 8 := ![y 0,y 2,false,y 1,y 3,false,y 4,false]
theorem liftBase (f : Fn (Input 8)) (h : Base 8 f) : Base 5 (liftF embed f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨b,rfl⟩
  · fin_cases i
    · exact Or.inr ⟨0,s,rfl⟩
    · exact Or.inr ⟨2,s,rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inr ⟨1,s,rfl⟩
    · exact Or.inr ⟨3,s,rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inr ⟨4,s,rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
def SmallLower : Prop := ∀ k, Build (Base 5) k bow → 7 ≤ k
theorem lower (base : SmallLower) (k : Nat) (h0 : Build (Base 8) k f0) : 10 ≤ k := by
  obtain ⟨n1,l1,h1⟩ := keepOne 2 false h0 (pick 16) (by decide) (pick 0) (pick 255) (by decide)
  have e1 : liftF (put 2 false) f0 = f1 := funext (all8 _ (by decide))
  rw [e1] at h1
  obtain ⟨n2,l2,h2⟩ := keepOne 7 false h1 (pick 1) (by decide) (pick 0) (pick 255) (by decide)
  have e2 : liftF (put 7 false) f1 = f2 := funext (all8 _ (by decide))
  rw [e2] at h2
  obtain ⟨n3,l3,h3⟩ := keepOne 5 false h2 (pick 1) (by decide) (pick 0) (pick 255) (by decide)
  have e3 : liftF (put 5 false) f2 = f3 := funext (all8 _ (by decide))
  rw [e3] at h3
  have hc := mapBuild embed h3 liftBase
  have he : liftF embed f3 = bow := funext (all5 _ (by decide))
  have := base n3 (he ▸ hc)
  omega
def target (x : Input 8) : Bool := decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem targetEq : target = f0 := funext (all8 _ (by decide))
def witness : List Gate := [⟨.or,[6,7]⟩, ⟨.or,[3,4]⟩, ⟨.or,[1,2]⟩, ⟨.or,[5,8]⟩, ⟨.or,[4,11]⟩, ⟨.or,[3,11]⟩, ⟨.and,[10,12]⟩, ⟨.and,[0,13]⟩, ⟨.and,[9,8]⟩, ⟨.or,[14,15]⟩, ⟨.or,[17,16]⟩]
theorem ok : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩
theorem outputs : ∀ x : Input 8, Circuit.eval ⟨witness,18⟩ (List.ofFn x) = f0 x := all8 _ (by decide)
def Original : Prop := ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem finish (base : SmallLower) : Original := by
  intro gs o hg _ he
  by_cases withNot : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨k,hk,hb⟩ := root 8 gs o hg
    have e : (fun x : Fin 8 → Bool => PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs,o⟩ (List.ofFn x)) = f0 :=
      funext (fun x => (he x).trans (congrFun targetEq x))
    rw [e] at hb
    have hl := lower base k hb
    have hc := cnt_lt withNot
    exact ⟨witness,18,ok,by change 11 ≤ gs.length; omega,
      fun x => (outputs x).trans (congrFun targetEq.symm x)⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g h
    obtain ⟨op,ar⟩ := hg g h
    rcases op with h₁ | h₂ | h₃
    · exact ⟨Or.inl h₁,ar⟩
    · exact ⟨Or.inr h₂,ar⟩
    · exact (withNot ⟨_,h,h₃⟩).elim


end BowtieReduction

namespace BowtieLink


open PEqualNP.Outside.L_meta_118935.FreeGateElim PEqualNP.Outside.L_meta_118935.FreeGateInputs PEqualNP.Outside.L_meta_118935.SignedWordPool PEqualNP.Outside.L_meta_118935.BowtieOrbits PEqualNP.Outside.L_meta_118935.BowtieReduction
def assignment (r : Row) (i : Fin 5) : Bool := r.val.testBit i.val
theorem start (f : Fn (Input 5)) (h : Base 5 f) : pool p374 (liftF assignment f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · cases b
    · refine ⟨0,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (K false) r = val 0 r)
    · refine ⟨4294967295,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (K true) r = val 4294967295 r)
  · fin_cases i <;> cases s
    · refine ⟨2863311530,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 0 false) r = val 2863311530 r)
    · refine ⟨1431655765,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 0 true) r = val 1431655765 r)
    · refine ⟨3435973836,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 1 false) r = val 3435973836 r)
    · refine ⟨858993459,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 1 true) r = val 858993459 r)
    · refine ⟨4042322160,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 2 false) r = val 4042322160 r)
    · refine ⟨252645135,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 2 true) r = val 252645135 r)
    · refine ⟨4278255360,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 3 false) r = val 4278255360 r)
    · refine ⟨16711935,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 3 true) r = val 16711935 r)
    · refine ⟨4294901760,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 4 false) r = val 4294901760 r)
    · refine ⟨65535,by decide,funext ?_⟩
      exact (by decide : ∀ r : Row, liftF assignment (lit 4 true) r = val 65535 r)
theorem baseProof : SmallLower := by
  intro k h
  have hb := mapBuild assignment h start
  have e : liftF assignment bow = val 4294899848 := funext (by decide : ∀ r : Row, liftF assignment bow r = val 4294899848 r)
  rw [e] at hb
  exact r1084 k (fromSame (by decide) (by decide : same 4294899848 67447) hb)

end BowtieLink

end PEqualNP.Outside.L_meta_118935

theorem PEqualNP.Outside.L_meta_118935 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_118935.BowtieReduction.finish PEqualNP.Outside.L_meta_118935.BowtieLink.baseProof
