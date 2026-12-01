import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121904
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


open PEqualNP.Outside.L_meta_121904.FreeGateElim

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


open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_121904.FreeGateElim PEqualNP.Outside.L_meta_121904.FreeGateInputs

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


open PEqualNP.Outside.L_meta_121904.FreeGateElim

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

open PEqualNP.Outside.L_meta_121904.FreeGateElim PEqualNP.Outside.L_meta_121904.SignedWordPool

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

namespace K4Orbits

open PEqualNP.Outside.L_meta_121904.SignedWordPool PEqualNP.Outside.L_meta_121904.SignedTiny
def p0 : List W := [0,65537,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294901758,4294967295]
def p1 : List W := [0,16843009,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278124286,4294967295]
def p2 : List W := [0,131074,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294836221,4294967295]
def p3 : List W := [0,196611,327685,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294770684,4294967295]
def p4 : List W := [0,196611,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294770684,4294967295]
def p5 : List W := [0,16843009,33686018,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4261281277,4278124286,4294967295]
def p6 : List W := [0,196611,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294770684,4294967295]
def p7 : List W := [0,16843009,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4278124286,4294967295]
def p8 : List W := [0,196611,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294770684,4294967295]
def p9 : List W := [0,196611,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294770684,4294967295]
def p10 : List W := [0,196611,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294770684,4294967295]
def p11 : List W := [0,16843009,50529027,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4244438268,4278124286,4294967295]
def p12 : List W := [0,196611,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294770684,4294967295]
def p13 : List W := [0,16843009,50529027,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4244438268,4278124286,4294967295]
def p14 : List W := [0,196611,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294770684,4294967295]
def p15 : List W := [0,16843009,50529027,235802126,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4059165169,4244438268,4278124286,4294967295]
def p16 : List W := [0,196611,983055,16515324,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278451971,4293984240,4294770684,4294967295]
def p17 : List W := [0,196611,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294770684,4294967295]
def p18 : List W := [0,196611,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294770684,4294967295]
def p19 : List W := [0,196611,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294770684,4294967295]
def p20 : List W := [0,196611,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294770684,4294967295]
def p21 : List W := [0,196611,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294770684,4294967295]
def p22 : List W := [0,196611,983055,16711935,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4278255360,4293984240,4294770684,4294967295]
def p23 : List W := [0,196611,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294770684,4294967295]
def p24 : List W := [0,196611,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294770684,4294967295]
def p25 : List W := [0,196611,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294770684,4294967295]
def p26 : List W := [0,16843009,50529027,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4244438268,4278124286,4294967295]
def p27 : List W := [0,196611,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294770684,4294967295]
def p28 : List W := [0,196611,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294770684,4294967295]
def p29 : List W := [0,16843009,50529027,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4244438268,4278124286,4294967295]
def p30 : List W := [0,196611,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294770684,4294967295]
def p31 : List W := [0,196611,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p32 : List W := [0,16843009,50529027,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4244438268,4278124286,4294967295]
def p33 : List W := [0,196611,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p34 : List W := [0,196611,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p35 : List W := [0,196611,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p36 : List W := [0,196611,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p37 : List W := [0,196611,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p38 : List W := [0,196611,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p39 : List W := [0,196611,983055,16711935,252645135,858993459,1431590228,1431655765,2863311530,2863377067,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p40 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,1431786839,2863180456,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p41 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p42 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p43 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p44 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p45 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p46 : List W := [0,327685,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294639610,4294967295]
def p47 : List W := [0,327685,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294639610,4294967295]
def p48 : List W := [0,327685,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294639610,4294967295]
def p49 : List W := [0,327685,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294639610,4294967295]
def p50 : List W := [0,327685,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294639610,4294967295]
def p51 : List W := [0,327685,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294639610,4294967295]
def p52 : List W := [0,327685,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294639610,4294967295]
def p53 : List W := [0,327685,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294639610,4294967295]
def p54 : List W := [0,327685,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294639610,4294967295]
def p55 : List W := [0,327685,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p56 : List W := [0,327685,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p57 : List W := [0,327685,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p58 : List W := [0,327685,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p59 : List W := [0,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4294967295]
def p60 : List W := [0,131074,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294836221,4294967295]
def p61 : List W := [0,524296,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294442999,4294967295]
def p62 : List W := [0,33686018,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4261281277,4294967295]
def p63 : List W := [0,655370,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294311925,4294967295]
def p64 : List W := [0,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4294967295]
def p65 : List W := [0,655370,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294311925,4294967295]
def p66 : List W := [0,33686018,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4261281277,4294967295]
def p67 : List W := [0,655370,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294311925,4294967295]
def p68 : List W := [0,655370,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294311925,4294967295]
def p69 : List W := [0,50529027,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4244438268,4294967295]
def p70 : List W := [0,655370,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294311925,4294967295]
def p71 : List W := [0,50529027,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4244438268,4294967295]
def p72 : List W := [0,655370,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294311925,4294967295]
def p73 : List W := [0,33686018,50529027,218959117,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4076008178,4244438268,4261281277,4294967295]
def p74 : List W := [0,655370,983055,16056565,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278910730,4293984240,4294311925,4294967295]
def p75 : List W := [0,655370,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294311925,4294967295]
def p76 : List W := [0,655370,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294311925,4294967295]
def p77 : List W := [0,655370,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294311925,4294967295]
def p78 : List W := [0,50529027,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4244438268,4294967295]
def p79 : List W := [0,655370,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294311925,4294967295]
def p80 : List W := [0,50529027,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4244438268,4294967295]
def p81 : List W := [0,655370,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294311925,4294967295]
def p82 : List W := [0,655370,983055,16711935,251989765,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042977530,4278255360,4293984240,4294311925,4294967295]
def p83 : List W := [0,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4294967295]
def p84 : List W := [0,655370,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294311925,4294967295]
def p85 : List W := [0,655370,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294311925,4294967295]
def p86 : List W := [0,655370,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294311925,4294967295]
def p87 : List W := [0,50529027,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4244438268,4294967295]
def p88 : List W := [0,655370,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294311925,4294967295]
def p89 : List W := [0,50529027,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4244438268,4294967295]
def p90 : List W := [0,655370,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294311925,4294967295]
def p91 : List W := [0,50529027,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4244438268,4294967295]
def p92 : List W := [0,655370,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294311925,4294967295]
def p93 : List W := [0,168430090,252645135,825307441,858993459,1431655765,2863311530,3435973836,3469659854,4042322160,4126537205,4294967295]
def p94 : List W := [0,655370,983055,16711935,252645135,858862385,858993459,1431655765,2863311530,3435973836,3436104910,4042322160,4278255360,4293984240,4294311925,4294967295]
def p95 : List W := [0,655370,983055,16711935,252645135,858993459,859517755,1431655765,2863311530,3435449540,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p96 : List W := [0,655370,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p97 : List W := [0,50529027,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4244438268,4294967295]
def p98 : List W := [0,655370,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p99 : List W := [0,50529027,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4244438268,4294967295]
def p100 : List W := [0,655370,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p101 : List W := [0,655370,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p102 : List W := [0,33686018,50529027,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4244438268,4261281277,4294967295]
def p103 : List W := [0,655370,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p104 : List W := [0,655370,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p105 : List W := [0,33686018,50529027,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4244438268,4261281277,4294967295]
def p106 : List W := [0,655370,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p107 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p108 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p109 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p110 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p111 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p112 : List W := [0,786444,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294180851,4294967295]
def p113 : List W := [0,786444,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294180851,4294967295]
def p114 : List W := [0,786444,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294180851,4294967295]
def p115 : List W := [0,786444,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294180851,4294967295]
def p116 : List W := [0,786444,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294180851,4294967295]
def p117 : List W := [0,786444,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294180851,4294967295]
def p118 : List W := [0,786444,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294180851,4294967295]
def p119 : List W := [0,786444,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294180851,4294967295]
def p120 : List W := [0,786444,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p121 : List W := [0,33686018,50529027,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4244438268,4261281277,4294967295]
def p122 : List W := [0,786444,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p123 : List W := [0,786444,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p124 : List W := [0,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p125 : List W := [0,983055,1114129,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293853166,4293984240,4294967295]
def p126 : List W := [0,983055,2228258,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4292739037,4293984240,4294967295]
def p127 : List W := [0,983055,3145776,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4291821519,4293984240,4294967295]
def p128 : List W := [0,983055,3342387,4128831,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4290838464,4291624908,4293984240,4294967295]
def p129 : List W := [0,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4294967295]
def p130 : List W := [0,983055,3342387,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4291624908,4293984240,4294967295]
def p131 : List W := [0,983055,3342387,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4291624908,4293984240,4294967295]
def p132 : List W := [0,50529027,84215045,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4210752250,4244438268,4294967295]
def p133 : List W := [0,983055,3342387,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4291624908,4293984240,4294967295]
def p134 : List W := [0,983055,3342387,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4291624908,4293984240,4294967295]
def p135 : List W := [0,983055,3342387,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4291624908,4293984240,4294967295]
def p136 : List W := [0,983055,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4293984240,4294967295]
def p137 : List W := [0,983055,3342387,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4291624908,4293984240,4294967295]
def p138 : List W := [0,50529027,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4244438268,4294967295]
def p139 : List W := [0,983055,3342387,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4291624908,4293984240,4294967295]
def p140 : List W := [0,50529027,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4244438268,4294967295]
def p141 : List W := [0,983055,3342387,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4291624908,4293984240,4294967295]
def p142 : List W := [0,50529027,84215045,252645135,842150450,858993459,1431655765,2863311530,3435973836,3452816845,4042322160,4210752250,4244438268,4294967295]
def p143 : List W := [0,983055,3342387,16711935,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4278255360,4291624908,4293984240,4294967295]
def p144 : List W := [0,983055,3342387,16711935,252645135,255790911,858993459,1431655765,2863311530,3435973836,4039176384,4042322160,4278255360,4291624908,4293984240,4294967295]
def p145 : List W := [0,983055,3342387,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4291624908,4293984240,4294967295]
def p146 : List W := [0,983055,3342387,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4291624908,4293984240,4294967295]
def p147 : List W := [0,983055,3342387,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4291624908,4293984240,4294967295]
def p148 : List W := [0,983055,3342387,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4291624908,4293984240,4294967295]
def p149 : List W := [0,983055,3342387,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4291624908,4293984240,4294967295]
def p150 : List W := [0,983055,3342387,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4291624908,4293984240,4294967295]
def p151 : List W := [0,983055,3342387,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p152 : List W := [0,983055,3342387,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p153 : List W := [0,50529027,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4244438268,4294967295]
def p154 : List W := [0,983055,3342387,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p155 : List W := [0,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4294967295]
def p156 : List W := [0,983055,3342387,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p157 : List W := [0,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4294967295]
def p158 : List W := [0,983055,3342387,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p159 : List W := [0,983055,3342387,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p160 : List W := [0,983055,3342387,16711935,252645135,858993459,1430541636,1431655765,2863311530,2864425659,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p161 : List W := [0,983055,3342387,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p162 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p163 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,1433884023,2861083272,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p164 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p165 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p166 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p167 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p168 : List W := [0,983055,5570645,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4289396650,4293984240,4294967295]
def p169 : List W := [0,983055,5570645,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4289396650,4293984240,4294967295]
def p170 : List W := [0,983055,5570645,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4289396650,4293984240,4294967295]
def p171 : List W := [0,983055,5570645,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4289396650,4293984240,4294967295]
def p172 : List W := [0,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4294967295]
def p173 : List W := [0,983055,5570645,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4289396650,4293984240,4294967295]
def p174 : List W := [0,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4294967295]
def p175 : List W := [0,983055,5570645,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4289396650,4293984240,4294967295]
def p176 : List W := [0,983055,5570645,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4289396650,4293984240,4294967295]
def p177 : List W := [0,983055,5570645,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p178 : List W := [0,983055,5570645,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p179 : List W := [0,983055,5570645,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p180 : List W := [0,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p181 : List W := [0,983055,2228258,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4292739037,4293984240,4294967295]
def p182 : List W := [0,983055,8913032,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4286054263,4293984240,4294967295]
def p183 : List W := [0,983055,10485920,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4284481375,4293984240,4294967295]
def p184 : List W := [0,50529027,168430090,185273099,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4109694196,4126537205,4244438268,4294967295]
def p185 : List W := [0,983055,11141290,11468975,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283498320,4283826005,4293984240,4294967295]
def p186 : List W := [0,983055,11141290,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4283826005,4293984240,4294967295]
def p187 : List W := [0,983055,11141290,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4283826005,4293984240,4294967295]
def p188 : List W := [0,983055,11141290,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4283826005,4293984240,4294967295]
def p189 : List W := [0,983055,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4293984240,4294967295]
def p190 : List W := [0,983055,11141290,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4283826005,4293984240,4294967295]
def p191 : List W := [0,983055,11141290,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4283826005,4293984240,4294967295]
def p192 : List W := [0,983055,11141290,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4283826005,4293984240,4294967295]
def p193 : List W := [0,50529027,168430090,252645135,825307441,858993459,1431655765,2863311530,3435973836,3469659854,4042322160,4126537205,4244438268,4294967295]
def p194 : List W := [0,983055,11141290,16711935,251989765,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042977530,4278255360,4283826005,4293984240,4294967295]
def p195 : List W := [0,50529027,168430090,252645135,858993459,993737531,1431655765,2863311530,3301229764,3435973836,4042322160,4126537205,4244438268,4294967295]
def p196 : List W := [0,983055,11141290,16711935,252645135,263131055,858993459,1431655765,2863311530,3435973836,4031836240,4042322160,4278255360,4283826005,4293984240,4294967295]
def p197 : List W := [0,983055,11141290,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4283826005,4293984240,4294967295]
def p198 : List W := [0,983055,11141290,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4283826005,4293984240,4294967295]
def p199 : List W := [0,983055,11141290,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4283826005,4293984240,4294967295]
def p200 : List W := [0,983055,11141290,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4283826005,4293984240,4294967295]
def p201 : List W := [0,983055,11141290,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4283826005,4293984240,4294967295]
def p202 : List W := [0,983055,11141290,16711935,252645135,856765201,858993459,1431655765,2863311530,3435973836,3438202094,4042322160,4278255360,4283826005,4293984240,4294967295]
def p203 : List W := [0,983055,11141290,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4283826005,4293984240,4294967295]
def p204 : List W := [0,983055,11141290,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p205 : List W := [0,983055,11141290,16711935,252645135,858993459,867906491,1431655765,2863311530,3427060804,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p206 : List W := [0,983055,11141290,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p207 : List W := [0,983055,11141290,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p208 : List W := [0,983055,11141290,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p209 : List W := [0,50529027,168430090,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4126537205,4244438268,4294967295]
def p210 : List W := [0,983055,11141290,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p211 : List W := [0,50529027,168430090,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4126537205,4244438268,4294967295]
def p212 : List W := [0,983055,11141290,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p213 : List W := [0,50529027,168430090,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4126537205,4244438268,4294967295]
def p214 : List W := [0,983055,11141290,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p215 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p216 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p217 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p218 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p219 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p220 : List W := [0,983055,13369548,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4281597747,4293984240,4294967295]
def p221 : List W := [0,983055,13369548,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4281597747,4293984240,4294967295]
def p222 : List W := [0,983055,13369548,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4281597747,4293984240,4294967295]
def p223 : List W := [0,983055,13369548,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4281597747,4293984240,4294967295]
def p224 : List W := [0,983055,13369548,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4281597747,4293984240,4294967295]
def p225 : List W := [0,983055,13369548,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4281597747,4293984240,4294967295]
def p226 : List W := [0,983055,13369548,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p227 : List W := [0,50529027,168430090,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4126537205,4244438268,4294967295]
def p228 : List W := [0,983055,13369548,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p229 : List W := [0,983055,13369548,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p230 : List W := [0,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p231 : List W := [0,50529027,67372036,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4227595259,4244438268,4294967295]
def p232 : List W := [0,983055,3145776,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4291821519,4293984240,4294967295]
def p233 : List W := [0,983055,5242960,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4289724335,4293984240,4294967295]
def p234 : List W := [0,983055,10485920,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4284481375,4293984240,4294967295]
def p235 : List W := [0,983055,12583104,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4282384191,4293984240,4294967295]
def p236 : List W := [0,983055,15728880,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4279238415,4293984240,4294967295]
def p237 : List W := [0,983055,15728880,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4279238415,4293984240,4294967295]
def p238 : List W := [0,983055,15728880,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4279238415,4293984240,4294967295]
def p239 : List W := [0,983055,15728880,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4279238415,4293984240,4294967295]
def p240 : List W := [0,50529027,202116108,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4092851187,4244438268,4294967295]
def p241 : List W := [0,983055,15728880,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4279238415,4293984240,4294967295]
def p242 : List W := [0,983055,15728880,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4279238415,4293984240,4294967295]
def p243 : List W := [0,983055,15728880,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4279238415,4293984240,4294967295]
def p244 : List W := [0,983055,15728880,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4279238415,4293984240,4294967295]
def p245 : List W := [0,50529027,202116108,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4092851187,4244438268,4294967295]
def p246 : List W := [0,983055,15728880,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4279238415,4293984240,4294967295]
def p247 : List W := [0,50529027,202116108,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4092851187,4244438268,4294967295]
def p248 : List W := [0,983055,15728880,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4279238415,4293984240,4294967295]
def p249 : List W := [0,50529027,202116108,252645135,858993459,1364283729,1431655765,2863311530,2930683566,3435973836,4042322160,4092851187,4244438268,4294967295]
def p250 : List W := [0,983055,15728880,16711935,252645135,855847683,858993459,1431655765,2863311530,3435973836,3439119612,4042322160,4278255360,4279238415,4293984240,4294967295]
def p251 : List W := [0,50529027,202116108,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4092851187,4244438268,4294967295]
def p252 : List W := [0,983055,15728880,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4279238415,4293984240,4294967295]
def p253 : List W := [0,983055,15728880,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p254 : List W := [0,50529027,202116108,252645135,858993459,1431655765,1566399837,2728567458,2863311530,3435973836,4042322160,4092851187,4244438268,4294967295]
def p255 : List W := [0,983055,15728880,16711935,252645135,858993459,871576563,1431655765,2863311530,3423390732,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p256 : List W := [0,50529027,202116108,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4092851187,4244438268,4294967295]
def p257 : List W := [0,983055,15728880,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p258 : List W := [0,50529027,202116108,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4092851187,4244438268,4294967295]
def p259 : List W := [0,983055,15728880,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p260 : List W := [0,983055,15728880,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p261 : List W := [0,983055,15728880,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p262 : List W := [0,983055,15728880,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p263 : List W := [0,983055,15728880,16711935,252645135,858993459,1426412805,1431655765,2863311530,2868554490,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p264 : List W := [0,983055,15728880,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p265 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p266 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,1442141685,2852825610,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p267 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p268 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p269 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p270 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p271 : List W := [0,983055,16711935,50529027,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4244438268,4278255360,4293984240,4294967295]
def p272 : List W := [0,983055,16711935,50529027,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4244438268,4278255360,4293984240,4294967295]
def p273 : List W := [0,983055,16711935,50529027,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4244438268,4278255360,4293984240,4294967295]
def p274 : List W := [0,983055,16711935,50529027,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4244438268,4278255360,4293984240,4294967295]
def p275 : List W := [0,983055,16711935,50529027,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4244438268,4278255360,4293984240,4294967295]
def p276 : List W := [0,983055,16711935,50529027,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p277 : List W := [0,983055,16711935,50529027,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p278 : List W := [0,983055,16711935,50529027,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p279 : List W := [0,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p280 : List W := [0,983055,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4293984240,4294967295]
def p281 : List W := [0,983055,16711935,84215045,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4210752250,4278255360,4293984240,4294967295]
def p282 : List W := [0,983055,16711935,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4278255360,4293984240,4294967295]
def p283 : List W := [0,983055,16711935,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4278255360,4293984240,4294967295]
def p284 : List W := [0,983055,16711935,84215045,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4210752250,4278255360,4293984240,4294967295]
def p285 : List W := [0,983055,16711935,84215045,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p286 : List W := [0,983055,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p287 : List W := [0,983055,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p288 : List W := [0,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p289 : List W := [0,983055,16711935,168430090,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4126537205,4278255360,4293984240,4294967295]
def p290 : List W := [0,983055,16711935,168430090,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4126537205,4278255360,4293984240,4294967295]
def p291 : List W := [0,983055,16711935,168430090,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4126537205,4278255360,4293984240,4294967295]
def p292 : List W := [0,983055,16711935,168430090,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4126537205,4278255360,4293984240,4294967295]
def p293 : List W := [0,983055,16711935,168430090,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4126537205,4278255360,4293984240,4294967295]
def p294 : List W := [0,983055,16711935,168430090,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p295 : List W := [0,983055,16711935,168430090,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p296 : List W := [0,983055,16711935,168430090,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p297 : List W := [0,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p298 : List W := [0,983055,16711935,202116108,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4092851187,4278255360,4293984240,4294967295]
def p299 : List W := [0,983055,16711935,202116108,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4092851187,4278255360,4293984240,4294967295]
def p300 : List W := [0,983055,16711935,202116108,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4092851187,4278255360,4293984240,4294967295]
def p301 : List W := [0,983055,16711935,202116108,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4092851187,4278255360,4293984240,4294967295]
def p302 : List W := [0,983055,16711935,202116108,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4092851187,4278255360,4293984240,4294967295]
def p303 : List W := [0,983055,16711935,202116108,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p304 : List W := [0,983055,16711935,202116108,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p305 : List W := [0,983055,16711935,202116108,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p306 : List W := [0,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p307 : List W := [0,983055,16711935,251662080,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4043305215,4278255360,4293984240,4294967295]
def p308 : List W := [0,983055,16711935,251662080,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4043305215,4278255360,4293984240,4294967295]
def p309 : List W := [0,983055,16711935,251662080,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4043305215,4278255360,4293984240,4294967295]
def p310 : List W := [0,983055,16711935,251662080,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4043305215,4278255360,4293984240,4294967295]
def p311 : List W := [0,983055,16711935,251662080,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4043305215,4278255360,4293984240,4294967295]
def p312 : List W := [0,983055,16711935,251662080,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p313 : List W := [0,983055,16711935,251662080,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p314 : List W := [0,983055,16711935,251662080,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p315 : List W := [0,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p316 : List W := [0,983055,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4293984240,4294967295]
def p317 : List W := [0,983055,16711935,89458005,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4205509290,4278255360,4293984240,4294967295]
def p318 : List W := [0,983055,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4293984240,4294967295]
def p319 : List W := [0,983055,16711935,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4293984240,4294967295]
def p320 : List W := [0,983055,16711935,252645135,267390960,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4027576335,4042322160,4278255360,4293984240,4294967295]
def p321 : List W := [0,983055,16711935,252645135,268374015,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4026593280,4042322160,4278255360,4293984240,4294967295]
def p322 : List W := [0,983055,16711935,252645135,268374015,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4026593280,4042322160,4278255360,4293984240,4294967295]
def p323 : List W := [0,983055,16711935,252645135,268374015,805318656,858993459,1431655765,2863311530,3435973836,3489648639,4026593280,4042322160,4278255360,4293984240,4294967295]
def p324 : List W := [0,983055,16711935,252645135,268374015,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4026593280,4042322160,4278255360,4293984240,4294967295]
def p325 : List W := [0,983055,16711935,252645135,268374015,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4026593280,4042322160,4278255360,4293984240,4294967295]
def p326 : List W := [0,983055,16711935,252645135,268374015,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4026593280,4042322160,4278255360,4293984240,4294967295]
def p327 : List W := [0,983055,16711935,252645135,268374015,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p328 : List W := [0,983055,16711935,252645135,268374015,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p329 : List W := [0,983055,16711935,252645135,268374015,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p330 : List W := [0,983055,16711935,252645135,268374015,858993459,1073692671,1431655765,2863311530,3221274624,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p331 : List W := [0,983055,16711935,252645135,268374015,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p332 : List W := [0,983055,16711935,252645135,268374015,858993459,1342197760,1431655765,2863311530,2952769535,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p333 : List W := [0,983055,16711935,252645135,268374015,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p334 : List W := [0,983055,16711935,252645135,268374015,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p335 : List W := [0,983055,16711935,252645135,268374015,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p336 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p337 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p338 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p339 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,1610571775,2684395520,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p340 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p341 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p342 : List W := [0,65537,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294901758,4294967295]
def p343 : List W := [0,917518,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294049777,4294967295]
def p344 : List W := [0,983055,1114129,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293853166,4293984240,4294967295]
def p345 : List W := [0,983055,15597806,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4279369489,4293984240,4294967295]
def p346 : List W := [0,983055,16711935,16843009,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278124286,4278255360,4293984240,4294967295]
def p347 : List W := [0,983055,16711935,235802126,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4059165169,4278255360,4293984240,4294967295]
def p348 : List W := [0,983055,16711935,252645135,269488144,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4025479151,4042322160,4278255360,4293984240,4294967295]
def p349 : List W := [0,983055,16711935,252645135,285217024,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4009750271,4042322160,4278255360,4293984240,4294967295]
def p350 : List W := [0,983055,16711935,252645135,286265616,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4008701679,4042322160,4278255360,4293984240,4294967295]
def p351 : List W := [0,983055,16711935,252645135,286331153,287248671,858993459,1431655765,2863311530,3435973836,4007718624,4008636142,4042322160,4278255360,4293984240,4294967295]
def p352 : List W := [0,983055,16711935,252645135,286331153,301928959,858993459,1431655765,2863311530,3435973836,3993038336,4008636142,4042322160,4278255360,4293984240,4294967295]
def p353 : List W := [0,983055,16711935,252645135,286331153,522133279,858993459,1431655765,2863311530,3435973836,3772834016,4008636142,4042322160,4278255360,4293984240,4294967295]
def p354 : List W := [0,983055,16711935,252645135,286331153,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4008636142,4042322160,4278255360,4293984240,4294967295]
def p355 : List W := [0,983055,16711935,252645135,286331153,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4008636142,4042322160,4278255360,4293984240,4294967295]
def p356 : List W := [0,983055,16711935,252645135,286331153,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4008636142,4042322160,4278255360,4293984240,4294967295]
def p357 : List W := [0,983055,16711935,252645135,286331153,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4008636142,4042322160,4278255360,4293984240,4294967295]
def p358 : List W := [0,983055,16711935,252645135,286331153,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p359 : List W := [0,983055,16711935,252645135,286331153,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p360 : List W := [0,983055,16711935,252645135,286331153,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p361 : List W := [0,983055,16711935,252645135,286331153,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p362 : List W := [0,983055,16711935,252645135,286331153,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p363 : List W := [0,983055,16711935,252645135,286331153,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p364 : List W := [0,983055,16711935,252645135,286331153,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p365 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p366 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p367 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p368 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p369 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p370 : List W := [0,131074,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294836221,4294967295]
def p371 : List W := [0,218959117,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4076008178,4294967295]
def p372 : List W := [0,851981,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294115314,4294967295]
def p373 : List W := [0,983055,2228258,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4292739037,4293984240,4294967295]
def p374 : List W := [0,983055,14483677,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4280483618,4293984240,4294967295]
def p375 : List W := [0,983055,16711935,33686018,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4261281277,4278255360,4293984240,4294967295]
def p376 : List W := [0,983055,16711935,218959117,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4076008178,4278255360,4293984240,4294967295]
def p377 : List W := [0,983055,16711935,252645135,538976288,572662306,858993459,1431655765,2863311530,3435973836,3722304989,3755991007,4042322160,4278255360,4293984240,4294967295]
def p378 : List W := [0,983055,16711935,252645135,570434048,572662306,858993459,1431655765,2863311530,3435973836,3722304989,3724533247,4042322160,4278255360,4293984240,4294967295]
def p379 : List W := [0,983055,16711935,252645135,572531232,572662306,858993459,1431655765,2863311530,3435973836,3722304989,3722436063,4042322160,4278255360,4293984240,4294967295]
def p380 : List W := [0,252645135,572662306,791621423,858993459,1431655765,2863311530,3435973836,3503345872,3722304989,4042322160,4294967295]
def p381 : List W := [0,983055,16711935,252645135,572662306,573514287,858993459,1431655765,2863311530,3435973836,3721453008,3722304989,4042322160,4278255360,4293984240,4294967295]
def p382 : List W := [0,983055,16711935,252645135,572662306,587145983,858993459,1431655765,2863311530,3435973836,3707821312,3722304989,4042322160,4278255360,4293984240,4294967295]
def p383 : List W := [0,983055,16711935,252645135,572662306,791621423,858993459,1431655765,2863311530,3435973836,3503345872,3722304989,4042322160,4278255360,4293984240,4294967295]
def p384 : List W := [0,983055,16711935,252645135,572662306,808464432,858993459,1431655765,2863311530,3435973836,3486502863,3722304989,4042322160,4278255360,4293984240,4294967295]
def p385 : List W := [0,983055,16711935,252645135,572662306,855651072,858993459,1431655765,2863311530,3435973836,3439316223,3722304989,4042322160,4278255360,4293984240,4294967295]
def p386 : List W := [0,983055,16711935,252645135,572662306,858796848,858993459,1431655765,2863311530,3435973836,3436170447,3722304989,4042322160,4278255360,4293984240,4294967295]
def p387 : List W := [0,983055,16711935,252645135,572662306,858993459,859779903,1431655765,2863311530,3435187392,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p388 : List W := [0,983055,16711935,252645135,572662306,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p389 : List W := [0,983055,16711935,252645135,572662306,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p390 : List W := [0,252645135,572662306,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,3722304989,4042322160,4294967295]
def p391 : List W := [0,983055,16711935,252645135,572662306,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p392 : List W := [0,983055,16711935,252645135,572662306,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p393 : List W := [0,252645135,572662306,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,3722304989,4042322160,4294967295]
def p394 : List W := [0,983055,16711935,252645135,572662306,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p395 : List W := [0,983055,16711935,252645135,572662306,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p396 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p397 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p398 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p399 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p400 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p401 : List W := [0,50529027,67372036,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4227595259,4244438268,4294967295]
def p402 : List W := [0,983055,3145776,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4291821519,4293984240,4294967295]
def p403 : List W := [0,50529027,185273099,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4109694196,4244438268,4294967295]
def p404 : List W := [0,983055,13566159,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4281401136,4293984240,4294967295]
def p405 : List W := [0,983055,16711935,252645135,269488144,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4025479151,4042322160,4278255360,4293984240,4294967295]
def p406 : List W := [0,983055,16711935,252645135,538976288,808464432,858993459,1431655765,2863311530,3435973836,3486502863,3755991007,4042322160,4278255360,4293984240,4294967295]
def p407 : List W := [0,983055,16711935,252645135,805318656,808464432,858993459,1431655765,2863311530,3435973836,3486502863,3489648639,4042322160,4278255360,4293984240,4294967295]
def p408 : List W := [0,50529027,252645135,858993459,1145324612,1195853639,1431655765,2863311530,3099113656,3149642683,3435973836,4042322160,4244438268,4294967295]
def p409 : List W := [0,983055,16711935,252645135,808464432,809447487,858993459,1431655765,2863311530,3435973836,3485519808,3486502863,4042322160,4278255360,4293984240,4294967295]
def p410 : List W := [0,50529027,252645135,858993459,1145324612,1330597711,1431655765,2863311530,2964369584,3149642683,3435973836,4042322160,4244438268,4294967295]
def p411 : List W := [0,983055,16711935,252645135,808464432,822030591,858993459,1431655765,2863311530,3435973836,3472936704,3486502863,4042322160,4278255360,4293984240,4294967295]
def p412 : List W := [0,50529027,252645135,858993459,1145324612,1347440720,1431655765,2863311530,2947526575,3149642683,3435973836,4042322160,4244438268,4294967295]
def p413 : List W := [0,983055,16711935,252645135,808464432,855651072,858993459,1431655765,2863311530,3435973836,3439316223,3486502863,4042322160,4278255360,4293984240,4294967295]
def p414 : List W := [0,50529027,252645135,858993459,1145324612,1414812756,1431655765,2863311530,2880154539,3149642683,3435973836,4042322160,4244438268,4294967295]
def p415 : List W := [0,983055,16711935,252645135,808464432,858796848,858993459,1431655765,2863311530,3435973836,3436170447,3486502863,4042322160,4278255360,4293984240,4294967295]
def p416 : List W := [0,983055,16711935,252645135,808464432,858993459,859779903,1431655765,2863311530,3435187392,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p417 : List W := [0,50529027,252645135,858993459,1145324612,1431655765,1600085855,2694881440,2863311530,3149642683,3435973836,4042322160,4244438268,4294967295]
def p418 : List W := [0,983055,16711935,252645135,808464432,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p419 : List W := [0,50529027,252645135,858993459,1145324612,1431655765,2004318071,2290649224,2863311530,3149642683,3435973836,4042322160,4244438268,4294967295]
def p420 : List W := [0,983055,16711935,252645135,808464432,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p421 : List W := [0,983055,16711935,252645135,808464432,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p422 : List W := [0,983055,16711935,252645135,808464432,858993459,1162167621,1431655765,2863311530,3132799674,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p423 : List W := [0,983055,16711935,252645135,808464432,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p424 : List W := [0,983055,16711935,252645135,808464432,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p425 : List W := [0,983055,16711935,252645135,808464432,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p426 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p427 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p428 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p429 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,1970632053,2324335242,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p430 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p431 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p432 : List W := [0,983055,16711935,252645135,855651072,858796848,858993459,1431655765,2863311530,3435973836,3436170447,3439316223,4042322160,4278255360,4293984240,4294967295]
def p433 : List W := [0,983055,16711935,252645135,855651072,858993459,859779903,1431655765,2863311530,3435187392,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p434 : List W := [0,983055,16711935,252645135,855651072,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p435 : List W := [0,252645135,808464432,858993459,1162167621,1431655765,2863311530,3132799674,3435973836,3486502863,4042322160,4294967295]
def p436 : List W := [0,252645135,808464432,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,3486502863,4042322160,4294967295]
def p437 : List W := [0,983055,16711935,252645135,855651072,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p438 : List W := [0,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p439 : List W := [0,50529027,67372036,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4227595259,4244438268,4294967295]
def p440 : List W := [0,983055,3145776,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4291821519,4293984240,4294967295]
def p441 : List W := [0,50529027,185273099,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4109694196,4244438268,4294967295]
def p442 : List W := [0,983055,13566159,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4281401136,4293984240,4294967295]
def p443 : List W := [0,983055,16711935,50332416,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4244634879,4278255360,4293984240,4294967295]
def p444 : List W := [0,983055,16711935,202312719,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4092654576,4278255360,4293984240,4294967295]
def p445 : List W := [0,983055,16711935,252645135,286265616,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4008701679,4042322160,4278255360,4293984240,4294967295]
def p446 : List W := [0,983055,16711935,252645135,572531232,858796848,858993459,1431655765,2863311530,3435973836,3436170447,3722436063,4042322160,4278255360,4293984240,4294967295]
def p447 : List W := [0,983055,16711935,252645135,858796848,858993459,859779903,1431655765,2863311530,3435187392,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p448 : List W := [0,50529027,252645135,858993459,1414812756,1431655765,1600085855,2694881440,2863311530,2880154539,3435973836,4042322160,4244438268,4294967295]
def p449 : List W := [0,983055,16711935,252645135,858796848,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p450 : List W := [0,983055,16711935,252645135,858796848,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p451 : List W := [0,983055,16711935,252645135,858796848,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p452 : List W := [0,983055,16711935,252645135,858796848,858993459,1145390149,1431655765,2863311530,3149577146,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p453 : List W := [0,983055,16711935,252645135,858796848,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p454 : List W := [0,983055,16711935,252645135,858796848,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p455 : List W := [0,983055,16711935,252645135,858796848,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p456 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p457 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p458 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p459 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,2004186997,2290780298,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p460 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p461 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p462 : List W := [0,983055,4128831,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4290838464,4293984240,4294967295]
def p463 : List W := [0,983055,12583104,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4282384191,4293984240,4294967295]
def p464 : List W := [0,983055,16711935,51315471,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4243651824,4278255360,4293984240,4294967295]
def p465 : List W := [0,983055,16711935,201329664,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4093637631,4278255360,4293984240,4294967295]
def p466 : List W := [0,983055,16711935,252645135,286593301,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4008373994,4042322160,4278255360,4293984240,4294967295]
def p467 : List W := [0,983055,16711935,252645135,573186602,858993459,859779903,1431655765,2863311530,3435187392,3435973836,3721780693,4042322160,4278255360,4293984240,4294967295]
def p468 : List W := [0,983055,16711935,252645135,858993459,859779903,872363007,1431655765,2863311530,3422604288,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p469 : List W := [0,983055,16711935,252645135,858993459,859779903,1061109567,1431655765,2863311530,3233857728,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p470 : List W := [0,983055,16711935,252645135,858993459,859779903,1145062464,1431655765,2863311530,3149904831,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p471 : List W := [0,983055,16711935,252645135,858993459,859779903,1145324612,1431655765,2863311530,3149642683,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p472 : List W := [0,983055,16711935,252645135,858993459,859779903,1347440720,1431655765,2863311530,2947526575,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p473 : List W := [0,983055,16711935,252645135,858993459,859779903,1426085120,1431655765,2863311530,2868882175,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p474 : List W := [0,983055,16711935,252645135,858993459,859779903,1431328080,1431655765,2863311530,2863639215,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p475 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,1432311135,2862656160,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p476 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,1442797055,2852170240,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p477 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,1600085855,2694881440,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p478 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,2004318071,2290649224,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p479 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,2004842367,2290124928,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p480 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p481 : List W := [0,983055,16711935,51315471,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4243651824,4278255360,4293984240,4294967295]
def p482 : List W := [0,50529027,252645135,538976288,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,3755991007,4042322160,4244438268,4294967295]
def p483 : List W := [0,983055,16711935,201329664,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4093637631,4278255360,4293984240,4294967295]
def p484 : List W := [0,983055,16711935,252645135,290787669,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4004179626,4042322160,4278255360,4293984240,4294967295]
def p485 : List W := [0,983055,16711935,252645135,581575338,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3713391957,4042322160,4278255360,4293984240,4294967295]
def p486 : List W := [0,50529027,252645135,858993459,1280068684,1431655765,1600085855,2694881440,2863311530,3014898611,3435973836,4042322160,4244438268,4294967295]
def p487 : List W := [0,983055,16711935,252645135,821047536,858993459,872363007,1431655765,2863311530,3422604288,3435973836,3473919759,4042322160,4278255360,4293984240,4294967295]
def p488 : List W := [0,50529027,252645135,858993459,1431655765,1549556828,1600085855,2694881440,2745410467,2863311530,3435973836,4042322160,4244438268,4294967295]
def p489 : List W := [0,983055,16711935,252645135,858993459,871379952,872363007,1431655765,2863311530,3422604288,3423587343,3435973836,4042322160,4278255360,4293984240,4294967295]
def p490 : List W := [0,50529027,252645135,858993459,1431655765,1600085855,2004318071,2290649224,2694881440,2863311530,3435973836,4042322160,4244438268,4294967295]
def p491 : List W := [0,983055,16711935,252645135,858993459,872363007,1061109567,1431655765,2863311530,3233857728,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p492 : List W := [0,50529027,252645135,858993459,1431655765,1600085855,2139062143,2155905152,2694881440,2863311530,3435973836,4042322160,4244438268,4294967295]
def p493 : List W := [0,983055,16711935,252645135,858993459,872363007,1073692671,1431655765,2863311530,3221274624,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p494 : List W := [0,983055,16711935,252645135,858993459,872363007,1140868096,1431655765,2863311530,3154099199,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p495 : List W := [0,983055,16711935,252645135,858993459,872363007,1145324612,1431655765,2863311530,3149642683,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p496 : List W := [0,983055,16711935,252645135,858993459,872363007,1347440720,1431655765,2863311530,2947526575,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p497 : List W := [0,983055,16711935,252645135,858993459,872363007,1426085120,1431655765,2863311530,2868882175,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p498 : List W := [0,983055,16711935,252645135,858993459,872363007,1431328080,1431655765,2863311530,2863639215,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p499 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,1432311135,2862656160,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p500 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,1442797055,2852170240,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p501 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,1600085855,2694881440,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p502 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,2004318071,2290649224,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p503 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,2013231103,2281736192,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p504 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p505 : List W := [0,983055,16711935,252645135,858993459,1061109567,1431655765,2004318071,2290649224,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294967295]
def p506 : List W := [0,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294967295]
def p507 : List W := [0,983055,16711935,252645135,858993459,1145324612,1431655765,2004318071,2290649224,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294967295]
def p508 : List W := [0,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294967295]
def p509 : List W := [0,983055,16711935,252645135,858993459,1347440720,1431655765,2004318071,2290649224,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294967295]
def p510 : List W := [0,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294967295]
def p511 : List W := [0,983055,16711935,252645135,858993459,1426085120,1431655765,2004318071,2290649224,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294967295]
def p512 : List W := [0,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294967295]
def p513 : List W := [0,983055,16711935,252645135,858993459,1431328080,1431655765,2004318071,2290649224,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294967295]
def p514 : List W := [0,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294967295]
def p515 : List W := [0,983055,16711935,252645135,858993459,1431655765,1432311135,2004318071,2290649224,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p516 : List W := [0,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p517 : List W := [0,983055,16711935,252645135,858993459,1431655765,1442797055,2004318071,2290649224,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p518 : List W := [0,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p519 : List W := [0,983055,16711935,252645135,858993459,1431655765,1600085855,2004318071,2290649224,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p520 : List W := [0,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p521 : List W := [0,458759,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294508536,4294967295]
def p522 : List W := [0,524296,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294442999,4294967295]
def p523 : List W := [0,983055,7798903,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4287168392,4293984240,4294967295]
def p524 : List W := [0,983055,8913032,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4286054263,4293984240,4294967295]
def p525 : List W := [0,983055,16711935,117901063,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4177066232,4278255360,4293984240,4294967295]
def p526 : List W := [0,983055,16711935,134744072,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4160223223,4278255360,4293984240,4294967295]
def p527 : List W := [0,983055,16711935,252645135,858993459,1431655765,1886417008,2004318071,2290649224,2408550287,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p528 : List W := [0,983055,16711935,252645135,858993459,1431655765,1996519168,2004318071,2290649224,2298448127,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p529 : List W := [0,983055,16711935,252645135,858993459,1431655765,2003859312,2004318071,2290649224,2291107983,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p530 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2004842367,2290124928,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p531 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2013231103,2281736192,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p532 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2139062143,2155905152,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p533 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p534 : List W := [0,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p535 : List W := [0,168430090,252645135,858993459,993737531,1431655765,2863311530,3301229764,3435973836,4042322160,4126537205,4294967295]
def p536 : List W := [0,168430090,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4126537205,4294967295]
def p537 : List W := [0,3342387,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4291624908,4294967295]
def p538 : List W := [0,3342387,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4291624908,4294967295]
def p539 : List W := [0,3342387,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4291624908,4294967295]
def p540 : List W := [0,3342387,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4291624908,4294967295]
def p541 : List W := [0,3342387,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4291624908,4294967295]
def p542 : List W := [0,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294967295]
def p543 : List W := [0,5570645,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4289396650,4294967295]
def p544 : List W := [0,5570645,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4289396650,4294967295]
def p545 : List W := [0,5570645,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4289396650,4294967295]
def p546 : List W := [0,5570645,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4289396650,4294967295]
def p547 : List W := [0,5570645,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4289396650,4294967295]
def p548 : List W := [0,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294967295]
def p549 : List W := [0,655370,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4294311925,4294967295]
def p550 : List W := [0,2228258,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4292739037,4294967295]
def p551 : List W := [0,8913032,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4286054263,4294967295]
def p552 : List W := [0,10485920,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4284481375,4294967295]
def p553 : List W := [0,11141290,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4283826005,4294967295]
def p554 : List W := [0,11141290,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4283826005,4294967295]
def p555 : List W := [0,11141290,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4283826005,4294967295]
def p556 : List W := [0,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4294967295]
def p557 : List W := [0,11141290,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4283826005,4294967295]
def p558 : List W := [0,11141290,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4283826005,4294967295]
def p559 : List W := [0,11141290,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4283826005,4294967295]
def p560 : List W := [0,11141290,16711935,251989765,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042977530,4278255360,4283826005,4294967295]
def p561 : List W := [0,11141290,16711935,252645135,263131055,858993459,1431655765,2863311530,3435973836,4031836240,4042322160,4278255360,4283826005,4294967295]
def p562 : List W := [0,11141290,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4283826005,4294967295]
def p563 : List W := [0,11141290,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4283826005,4294967295]
def p564 : List W := [0,11141290,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4283826005,4294967295]
def p565 : List W := [0,11141290,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4283826005,4294967295]
def p566 : List W := [0,11141290,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4283826005,4294967295]
def p567 : List W := [0,11141290,16711935,252645135,856765201,858993459,1431655765,2863311530,3435973836,3438202094,4042322160,4278255360,4283826005,4294967295]
def p568 : List W := [0,11141290,16711935,252645135,858993459,867906491,1431655765,2863311530,3427060804,3435973836,4042322160,4278255360,4283826005,4294967295]
def p569 : List W := [0,11141290,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4283826005,4294967295]
def p570 : List W := [0,11141290,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4283826005,4294967295]
def p571 : List W := [0,11141290,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4283826005,4294967295]
def p572 : List W := [0,11141290,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4283826005,4294967295]
def p573 : List W := [0,11141290,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4283826005,4294967295]
def p574 : List W := [0,11141290,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4283826005,4294967295]
def p575 : List W := [0,11141290,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4283826005,4294967295]
def p576 : List W := [0,11141290,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4283826005,4294967295]
def p577 : List W := [0,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4294967295]
def p578 : List W := [0,13369548,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4281597747,4294967295]
def p579 : List W := [0,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4294967295]
def p580 : List W := [0,15728880,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4279238415,4294967295]
def p581 : List W := [0,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4294967295]
def p582 : List W := [0,16711935,50529027,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4244438268,4278255360,4294967295]
def p583 : List W := [0,16711935,50529027,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4244438268,4278255360,4294967295]
def p584 : List W := [0,16711935,50529027,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4244438268,4278255360,4294967295]
def p585 : List W := [0,16711935,50529027,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4244438268,4278255360,4294967295]
def p586 : List W := [0,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294967295]
def p587 : List W := [0,16711935,53674803,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4241292492,4278255360,4294967295]
def p588 : List W := [0,16711935,84215045,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4210752250,4278255360,4294967295]
def p589 : List W := [0,16711935,84215045,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4294967295]
def p590 : List W := [0,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4294967295]
def p591 : List W := [0,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p592 : List W := [0,16711935,168430090,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4126537205,4278255360,4294967295]
def p593 : List W := [0,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4294967295]
def p594 : List W := [0,16711935,202116108,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4092851187,4278255360,4294967295]
def p595 : List W := [0,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4294967295]
def p596 : List W := [0,16711935,251662080,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4043305215,4278255360,4294967295]
def p597 : List W := [0,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4294967295]
def p598 : List W := [0,67372036,252645135,353703189,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3941264106,4042322160,4227595259,4294967295]
def p599 : List W := [0,3145776,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4291821519,4294967295]
def p600 : List W := [0,11141290,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4283826005,4294967295]
def p601 : List W := [0,168430090,252645135,353703189,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3941264106,4042322160,4126537205,4294967295]
def p602 : List W := [0,13369548,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4281597747,4294967295]
def p603 : List W := [0,202116108,252645135,353703189,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3941264106,4042322160,4092851187,4294967295]
def p604 : List W := [0,15728880,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4279238415,4294967295]
def p605 : List W := [0,16711935,17891601,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4277075694,4278255360,4294967295]
def p606 : List W := [0,16711935,35783202,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4259184093,4278255360,4294967295]
def p607 : List W := [0,16711935,50332416,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4244634879,4278255360,4294967295]
def p608 : List W := [0,252645135,353703189,522133279,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3772834016,3941264106,4042322160,4294967295]
def p609 : List W := [0,16711935,53674803,67044351,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4227922944,4241292492,4278255360,4294967295]
def p610 : List W := [0,16711935,53674803,89458005,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4205509290,4241292492,4278255360,4294967295]
def p611 : List W := [0,16711935,53674803,168430090,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4126537205,4241292492,4278255360,4294967295]
def p612 : List W := [0,16711935,53674803,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4241292492,4278255360,4294967295]
def p613 : List W := [0,16711935,53674803,202116108,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4092851187,4241292492,4278255360,4294967295]
def p614 : List W := [0,252645135,353703189,707406378,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3587560917,3941264106,4042322160,4294967295]
def p615 : List W := [0,16711935,53674803,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4241292492,4278255360,4294967295]
def p616 : List W := [0,16711935,53674803,251662080,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4043305215,4241292492,4278255360,4294967295]
def p617 : List W := [0,16711935,53674803,252645135,255790911,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4039176384,4042322160,4241292492,4278255360,4294967295]
def p618 : List W := [0,16711935,53674803,252645135,268374015,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4026593280,4042322160,4241292492,4278255360,4294967295]
def p619 : List W := [0,16711935,53674803,252645135,268374015,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4026593280,4042322160,4241292492,4278255360,4294967295]
def p620 : List W := [0,252645135,353703189,858993459,1061109567,1077952576,1431655765,2863311530,3217014719,3233857728,3435973836,3941264106,4042322160,4294967295]
def p621 : List W := [0,16711935,53674803,252645135,268374015,805318656,858993459,1431655765,2863311530,3435973836,3489648639,4026593280,4042322160,4241292492,4278255360,4294967295]
def p622 : List W := [0,252645135,353703189,858993459,1061109567,1145324612,1431655765,2863311530,3149642683,3233857728,3435973836,3941264106,4042322160,4294967295]
def p623 : List W := [0,16711935,53674803,252645135,268374015,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4026593280,4042322160,4241292492,4278255360,4294967295]
def p624 : List W := [0,16711935,53674803,252645135,268374015,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4026593280,4042322160,4241292492,4278255360,4294967295]
def p625 : List W := [0,252645135,353703189,858993459,1061109567,1431655765,1600085855,2694881440,2863311530,3233857728,3435973836,3941264106,4042322160,4294967295]
def p626 : List W := [0,16711935,53674803,252645135,268374015,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p627 : List W := [0,16711935,53674803,252645135,268374015,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p628 : List W := [0,252645135,353703189,858993459,1061109567,1431655765,2139062143,2155905152,2863311530,3233857728,3435973836,3941264106,4042322160,4294967295]
def p629 : List W := [0,16711935,53674803,252645135,268374015,858993459,1073692671,1431655765,2863311530,3221274624,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p630 : List W := [0,16711935,53674803,252645135,268374015,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p631 : List W := [0,16711935,53674803,252645135,268374015,858993459,1342197760,1431655765,2863311530,2952769535,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p632 : List W := [0,16711935,53674803,252645135,268374015,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p633 : List W := [0,16711935,53674803,252645135,268374015,858993459,1413764164,1431655765,2863311530,2881203131,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p634 : List W := [0,16711935,53674803,252645135,268374015,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p635 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p636 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,1467438967,2827528328,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p637 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p638 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,1610571775,2684395520,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p639 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p640 : List W := [0,16711935,53674803,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4241292492,4278255360,4294967295]
def p641 : List W := [0,16711935,89458005,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4205509290,4278255360,4294967295]
def p642 : List W := [0,16711935,89458005,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4205509290,4278255360,4294967295]
def p643 : List W := [0,16711935,89458005,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4205509290,4278255360,4294967295]
def p644 : List W := [0,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4294967295]
def p645 : List W := [0,10485920,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4284481375,4294967295]
def p646 : List W := [0,11141290,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4283826005,4294967295]
def p647 : List W := [0,168430090,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4126537205,4294967295]
def p648 : List W := [0,13369548,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4281597747,4294967295]
def p649 : List W := [0,202116108,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4092851187,4294967295]
def p650 : List W := [0,15728880,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4279238415,4294967295]
def p651 : List W := [0,16711935,35783202,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4259184093,4278255360,4294967295]
def p652 : List W := [0,16711935,143132808,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4151834487,4278255360,4294967295]
def p653 : List W := [0,16711935,167774720,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4127192575,4278255360,4294967295]
def p654 : List W := [0,16711935,168430090,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4126537205,4278255360,4294967295]
def p655 : List W := [0,252645135,707406378,791621423,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3503345872,3587560917,4042322160,4294967295]
def p656 : List W := [0,16711935,178916010,184486655,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4110480640,4116051285,4278255360,4294967295]
def p657 : List W := [0,16711935,178916010,202116108,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4092851187,4116051285,4278255360,4294967295]
def p658 : List W := [0,252645135,707406378,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3587560917,4042322160,4294967295]
def p659 : List W := [0,16711935,178916010,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4116051285,4278255360,4294967295]
def p660 : List W := [0,16711935,178916010,251662080,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4043305215,4116051285,4278255360,4294967295]
def p661 : List W := [0,16711935,178916010,252645135,263131055,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4031836240,4042322160,4116051285,4278255360,4294967295]
def p662 : List W := [0,16711935,178916010,252645135,268374015,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4026593280,4042322160,4116051285,4278255360,4294967295]
def p663 : List W := [0,16711935,178916010,252645135,268374015,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4026593280,4042322160,4116051285,4278255360,4294967295]
def p664 : List W := [0,252645135,858993459,1061109567,1077952576,1431655765,2863311530,3217014719,3233857728,3435973836,4042322160,4294967295]
def p665 : List W := [0,16711935,178916010,252645135,268374015,805318656,858993459,1431655765,2863311530,3435973836,3489648639,4026593280,4042322160,4116051285,4278255360,4294967295]
def p666 : List W := [0,252645135,858993459,1061109567,1145324612,1431655765,2863311530,3149642683,3233857728,3435973836,4042322160,4294967295]
def p667 : List W := [0,16711935,178916010,252645135,268374015,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4026593280,4042322160,4116051285,4278255360,4294967295]
def p668 : List W := [0,16711935,178916010,252645135,268374015,823210257,858993459,1431655765,2863311530,3435973836,3471757038,4026593280,4042322160,4116051285,4278255360,4294967295]
def p669 : List W := [0,16711935,178916010,252645135,268374015,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4026593280,4042322160,4116051285,4278255360,4294967295]
def p670 : List W := [0,252645135,858993459,1061109567,1431655765,1600085855,2694881440,2863311530,3233857728,3435973836,4042322160,4294967295]
def p671 : List W := [0,16711935,178916010,252645135,268374015,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p672 : List W := [0,16711935,178916010,252645135,268374015,858993459,1002126267,1431655765,2863311530,3292841028,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p673 : List W := [0,16711935,178916010,252645135,268374015,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p674 : List W := [0,252645135,858993459,1061109567,1431655765,2139062143,2155905152,2863311530,3233857728,3435973836,4042322160,4294967295]
def p675 : List W := [0,16711935,178916010,252645135,268374015,858993459,1073692671,1431655765,2863311530,3221274624,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p676 : List W := [0,16711935,178916010,252645135,268374015,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p677 : List W := [0,252645135,707406378,858993459,1061109567,1077952576,1431655765,2863311530,3217014719,3233857728,3435973836,3587560917,4042322160,4294967295]
def p678 : List W := [0,16711935,178916010,252645135,268374015,858993459,1342197760,1431655765,2863311530,2952769535,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p679 : List W := [0,252645135,707406378,858993459,1061109567,1145324612,1431655765,2863311530,3149642683,3233857728,3435973836,3587560917,4042322160,4294967295]
def p680 : List W := [0,16711935,178916010,252645135,268374015,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p681 : List W := [0,16711935,178916010,252645135,268374015,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p682 : List W := [0,16711935,178916010,252645135,268374015,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p683 : List W := [0,16711935,178916010,252645135,268374015,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p684 : List W := [0,16711935,178916010,252645135,268374015,858993459,1431655765,1610571775,2684395520,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p685 : List W := [0,16711935,178916010,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p686 : List W := [0,16711935,178916010,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4116051285,4278255360,4294967295]
def p687 : List W := [0,134744072,252645135,707406378,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3587560917,4042322160,4160223223,4294967295]
def p688 : List W := [0,12583104,16711935,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4282384191,4294967295]
def p689 : List W := [0,168430090,252645135,707406378,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3587560917,4042322160,4126537205,4294967295]
def p690 : List W := [0,13369548,16711935,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4281597747,4294967295]
def p691 : List W := [0,202116108,252645135,707406378,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,3587560917,4042322160,4092851187,4294967295]
def p692 : List W := [0,15728880,16711935,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4279238415,4294967295]
def p693 : List W := [0,252645135,707406378,858993459,1061109567,1431655765,1600085855,2694881440,2863311530,3233857728,3435973836,3587560917,4042322160,4294967295]
def p694 : List W := [0,16711935,214699212,252645135,268374015,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4026593280,4042322160,4080268083,4278255360,4294967295]
def p695 : List W := [0,252645135,707406378,858993459,1061109567,1431655765,2139062143,2155905152,2863311530,3233857728,3435973836,3587560917,4042322160,4294967295]
def p696 : List W := [0,16711935,214699212,252645135,268374015,858993459,1073692671,1431655765,2863311530,3221274624,3435973836,4026593280,4042322160,4080268083,4278255360,4294967295]
def p697 : List W := [0,16711935,214699212,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4294967295]
def p698 : List W := [0,16711935,214699212,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4080268083,4278255360,4294967295]
def p699 : List W := [0,16711935,252645135,268374015,286331153,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4008636142,4026593280,4042322160,4278255360,4294967295]
def p700 : List W := [0,16711935,252645135,268374015,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4026593280,4042322160,4278255360,4294967295]
def p701 : List W := [0,16711935,252645135,268374015,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4026593280,4042322160,4278255360,4294967295]
def p702 : List W := [0,16711935,252645135,268374015,805318656,858993459,1431655765,2863311530,3435973836,3489648639,4026593280,4042322160,4278255360,4294967295]
def p703 : List W := [0,16711935,252645135,268374015,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4026593280,4042322160,4278255360,4294967295]
def p704 : List W := [0,16711935,252645135,268374015,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4026593280,4042322160,4278255360,4294967295]
def p705 : List W := [0,16711935,252645135,268374015,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4026593280,4042322160,4278255360,4294967295]
def p706 : List W := [0,16711935,252645135,268374015,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4026593280,4042322160,4278255360,4294967295]
def p707 : List W := [0,16711935,252645135,268374015,858993459,1073692671,1431655765,2863311530,3221274624,3435973836,4026593280,4042322160,4278255360,4294967295]
def p708 : List W := [0,16711935,252645135,268374015,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4026593280,4042322160,4278255360,4294967295]
def p709 : List W := [0,16711935,252645135,268374015,858993459,1342197760,1431655765,2863311530,2952769535,3435973836,4026593280,4042322160,4278255360,4294967295]
def p710 : List W := [0,16711935,252645135,268374015,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4026593280,4042322160,4278255360,4294967295]
def p711 : List W := [0,16711935,252645135,268374015,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4026593280,4042322160,4278255360,4294967295]
def p712 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p713 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p714 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1610571775,2684395520,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p715 : List W := [0,7798903,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4287168392,4294967295]
def p716 : List W := [0,8913032,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4286054263,4294967295]
def p717 : List W := [0,11141290,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4283826005,4294967295]
def p718 : List W := [0,13369548,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4281597747,4294967295]
def p719 : List W := [0,15728880,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4279238415,4294967295]
def p720 : List W := [0,16711935,117901063,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4177066232,4278255360,4294967295]
def p721 : List W := [0,16711935,125241207,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4169726088,4278255360,4294967295]
def p722 : List W := [0,16711935,134744072,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4160223223,4278255360,4294967295]
def p723 : List W := [0,16711935,143132808,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4151834487,4278255360,4294967295]
def p724 : List W := [0,16711935,168430090,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4126537205,4278255360,4294967295]
def p725 : List W := [0,16711935,202116108,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4092851187,4278255360,4294967295]
def p726 : List W := [0,16711935,251662080,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4043305215,4278255360,4294967295]
def p727 : List W := [0,16711935,252645135,268374015,572662306,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3722304989,4026593280,4042322160,4278255360,4294967295]
def p728 : List W := [0,16711935,252645135,268374015,805318656,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3489648639,4026593280,4042322160,4278255360,4294967295]
def p729 : List W := [0,16711935,252645135,268374015,808464432,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3486502863,4026593280,4042322160,4278255360,4294967295]
def p730 : List W := [0,16711935,252645135,268374015,855651072,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,3439316223,4026593280,4042322160,4278255360,4294967295]
def p731 : List W := [0,16711935,252645135,268374015,858993459,872363007,1431655765,2004318071,2290649224,2863311530,3422604288,3435973836,4026593280,4042322160,4278255360,4294967295]
def p732 : List W := [0,16711935,252645135,268374015,858993459,1061109567,1431655765,2004318071,2290649224,2863311530,3233857728,3435973836,4026593280,4042322160,4278255360,4294967295]
def p733 : List W := [0,16711935,252645135,268374015,858993459,1073692671,1431655765,2004318071,2290649224,2863311530,3221274624,3435973836,4026593280,4042322160,4278255360,4294967295]
def p734 : List W := [0,16711935,252645135,268374015,858993459,1145324612,1431655765,2004318071,2290649224,2863311530,3149642683,3435973836,4026593280,4042322160,4278255360,4294967295]
def p735 : List W := [0,16711935,252645135,268374015,858993459,1342197760,1431655765,2004318071,2290649224,2863311530,2952769535,3435973836,4026593280,4042322160,4278255360,4294967295]
def p736 : List W := [0,16711935,252645135,268374015,858993459,1347440720,1431655765,2004318071,2290649224,2863311530,2947526575,3435973836,4026593280,4042322160,4278255360,4294967295]
def p737 : List W := [0,16711935,252645135,268374015,858993459,1426085120,1431655765,2004318071,2290649224,2863311530,2868882175,3435973836,4026593280,4042322160,4278255360,4294967295]
def p738 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1442797055,2004318071,2290649224,2852170240,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p739 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1600085855,2004318071,2290649224,2694881440,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p740 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1610571775,2004318071,2290649224,2684395520,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p741 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1879076864,2004318071,2290649224,2415890431,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p742 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1886417008,2004318071,2290649224,2408550287,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p743 : List W := [0,16711935,252645135,268374015,858993459,1431655765,1996519168,2004318071,2290649224,2298448127,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p744 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2004318071,2013231103,2281736192,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p745 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2004318071,2139062143,2155905152,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p746 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2004318071,2147450879,2147516416,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p747 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p748 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p749 : List W := [0,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4294967295]
def p750 : List W := [0,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4294967295]
def p751 : List W := [0,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4294967295]
def p752 : List W := [0,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4294967295]
def p753 : List W := [0,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4294967295]
def p754 : List W := [0,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4294967295]
def p755 : List W := [0,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4294967295]
def p756 : List W := [0,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4294967295]
def p757 : List W := [0,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4294967295]
def p758 : List W := [0,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4294967295]
def p759 : List W := [0,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4294967295]
def p760 : List W := [0,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4294967295]
def p761 : List W := [0,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294967295]
def move0 : Row → Row := ![0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]
def move1 : Row → Row := ![0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15,0,2,1,3,4,6,5,7,8,10,9,11,12,14,13,15]
def move2 : Row → Row := ![0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7]
def move3 : Row → Row := ![0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15,0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15]
def move4 : Row → Row := ![0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15]
def move5 : Row → Row := ![0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7]
def move6 : Row → Row := ![0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15,0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15]
def move7 : Row → Row := ![7,3,6,2,5,1,4,0,7,3,6,2,5,1,4,0,7,3,6,2,5,1,4,0,7,3,6,2,5,1,4,0]
def move8 : Row → Row := ![0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15,0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15]
def move9 : Row → Row := ![0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7]
def move10 : Row → Row := ![0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15,0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15]
def move11 : Row → Row := ![0,8,4,12,1,9,5,13,2,10,6,14,3,11,7,15,0,8,4,12,1,9,5,13,2,10,6,14,3,11,7,15]
def move12 : Row → Row := ![0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15,0,1,8,9,2,3,10,11,4,5,12,13,6,7,14,15]
def move13 : Row → Row := ![0,2,8,10,1,3,9,11,4,6,12,14,5,7,13,15,0,2,8,10,1,3,9,11,4,6,12,14,5,7,13,15]
def move14 : Row → Row := ![0,4,8,12,2,6,10,14,1,5,9,13,3,7,11,15,0,4,8,12,2,6,10,14,1,5,9,13,3,7,11,15]
def move15 : Row → Row := ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15,0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15]
def move16 : Row → Row := ![7,5,3,1,6,4,2,0,7,5,3,1,6,4,2,0,7,5,3,1,6,4,2,0,7,5,3,1,6,4,2,0]
def move17 : Row → Row := ![0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7]
def move18 : Row → Row := ![7,5,6,4,3,1,2,0,7,5,6,4,3,1,2,0,7,5,6,4,3,1,2,0,7,5,6,4,3,1,2,0]
def move19 : Row → Row := ![7,3,5,1,6,2,4,0,7,3,5,1,6,2,4,0,7,3,5,1,6,2,4,0,7,3,5,1,6,2,4,0]
def move20 : Row → Row := ![0,2,4,6,8,10,12,14,1,3,5,7,9,11,13,15,0,2,4,6,8,10,12,14,1,3,5,7,9,11,13,15]
def move21 : Row → Row := ![0,4,2,6,8,12,10,14,1,5,3,7,9,13,11,15,0,4,2,6,8,12,10,14,1,5,3,7,9,13,11,15]
def move22 : Row → Row := ![7,6,3,2,5,4,1,0,7,6,3,2,5,4,1,0,7,6,3,2,5,4,1,0,7,6,3,2,5,4,1,0]
def move23 : Row → Row := ![0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15,0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15]
def move24 : Row → Row := ![0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15,0,1,4,5,8,9,12,13,2,3,6,7,10,11,14,15]
def move25 : Row → Row := ![0,4,1,5,8,12,9,13,2,6,3,7,10,14,11,15,0,4,1,5,8,12,9,13,2,6,3,7,10,14,11,15]
def move26 : Row → Row := ![0,8,1,9,4,12,5,13,2,10,3,11,6,14,7,15,0,8,1,9,4,12,5,13,2,10,3,11,6,14,7,15]
def move27 : Row → Row := ![0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15,0,8,2,10,4,12,6,14,1,9,3,11,5,13,7,15]
set_option maxRecDepth 4096 in
theorem closedp1 : fullPool p1 := by decide
set_option maxRecDepth 4096 in
theorem closedp10 : fullPool p10 := by decide
set_option maxRecDepth 4096 in
theorem closedp101 : fullPool p101 := by decide
set_option maxRecDepth 4096 in
theorem closedp102 : fullPool p102 := by decide
set_option maxRecDepth 4096 in
theorem closedp103 : fullPool p103 := by decide
set_option maxRecDepth 4096 in
theorem closedp105 : fullPool p105 := by decide
set_option maxRecDepth 4096 in
theorem closedp106 : fullPool p106 := by decide
set_option maxRecDepth 4096 in
theorem closedp107 : fullPool p107 := by decide
set_option maxRecDepth 4096 in
theorem closedp108 : fullPool p108 := by decide
set_option maxRecDepth 4096 in
theorem closedp11 : fullPool p11 := by decide
set_option maxRecDepth 4096 in
theorem closedp110 : fullPool p110 := by decide
set_option maxRecDepth 4096 in
theorem closedp111 : fullPool p111 := by decide
set_option maxRecDepth 4096 in
theorem closedp12 : fullPool p12 := by decide
set_option maxRecDepth 4096 in
theorem closedp121 : fullPool p121 := by decide
set_option maxRecDepth 4096 in
theorem closedp129 : fullPool p129 := by decide
set_option maxRecDepth 4096 in
theorem closedp13 : fullPool p13 := by decide
set_option maxRecDepth 4096 in
theorem closedp132 : fullPool p132 := by decide
set_option maxRecDepth 4096 in
theorem closedp133 : fullPool p133 := by decide
set_option maxRecDepth 4096 in
theorem closedp136 : fullPool p136 := by decide
set_option maxRecDepth 4096 in
theorem closedp137 : fullPool p137 := by decide
set_option maxRecDepth 4096 in
theorem closedp138 : fullPool p138 := by decide
set_option maxRecDepth 4096 in
theorem closedp139 : fullPool p139 := by decide
set_option maxRecDepth 4096 in
theorem closedp14 : fullPool p14 := by decide
set_option maxRecDepth 4096 in
theorem closedp140 : fullPool p140 := by decide
set_option maxRecDepth 4096 in
theorem closedp141 : fullPool p141 := by decide
set_option maxRecDepth 4096 in
theorem closedp142 : fullPool p142 := by decide
set_option maxRecDepth 4096 in
theorem closedp143 : fullPool p143 := by decide
set_option maxRecDepth 4096 in
theorem closedp144 : fullPool p144 := by decide
set_option maxRecDepth 4096 in
theorem closedp145 : fullPool p145 := by decide
set_option maxRecDepth 4096 in
theorem closedp15 : fullPool p15 := by decide
set_option maxRecDepth 4096 in
theorem closedp153 : fullPool p153 := by decide
set_option maxRecDepth 4096 in
theorem closedp154 : fullPool p154 := by decide
set_option maxRecDepth 4096 in
theorem closedp155 : fullPool p155 := by decide
set_option maxRecDepth 4096 in
theorem closedp156 : fullPool p156 := by decide
set_option maxRecDepth 4096 in
theorem closedp157 : fullPool p157 := by decide
set_option maxRecDepth 4096 in
theorem closedp159 : fullPool p159 := by decide
set_option maxRecDepth 4096 in
theorem closedp16 : fullPool p16 := by decide
set_option maxRecDepth 4096 in
theorem closedp160 : fullPool p160 := by decide
set_option maxRecDepth 4096 in
theorem closedp162 : fullPool p162 := by decide
set_option maxRecDepth 4096 in
theorem closedp164 : fullPool p164 := by decide
set_option maxRecDepth 4096 in
theorem closedp165 : fullPool p165 := by decide
set_option maxRecDepth 4096 in
theorem closedp167 : fullPool p167 := by decide
set_option maxRecDepth 4096 in
theorem closedp172 : fullPool p172 := by decide
set_option maxRecDepth 4096 in
theorem closedp174 : fullPool p174 := by decide
set_option maxRecDepth 4096 in
theorem closedp184 : fullPool p184 := by decide
set_option maxRecDepth 4096 in
theorem closedp187 : fullPool p187 := by decide
set_option maxRecDepth 4096 in
theorem closedp192 : fullPool p192 := by decide
set_option maxRecDepth 4096 in
theorem closedp193 : fullPool p193 := by decide
set_option maxRecDepth 4096 in
theorem closedp195 : fullPool p195 := by decide
set_option maxRecDepth 4096 in
theorem closedp197 : fullPool p197 := by decide
set_option maxRecDepth 4096 in
theorem closedp198 : fullPool p198 := by decide
set_option maxRecDepth 4096 in
theorem closedp199 : fullPool p199 := by decide
set_option maxRecDepth 4096 in
theorem closedp201 : fullPool p201 := by decide
set_option maxRecDepth 4096 in
theorem closedp203 : fullPool p203 := by decide
set_option maxRecDepth 4096 in
theorem closedp204 : fullPool p204 := by decide
set_option maxRecDepth 4096 in
theorem closedp207 : fullPool p207 := by decide
set_option maxRecDepth 4096 in
theorem closedp208 : fullPool p208 := by decide
set_option maxRecDepth 4096 in
theorem closedp209 : fullPool p209 := by decide
set_option maxRecDepth 4096 in
theorem closedp210 : fullPool p210 := by decide
set_option maxRecDepth 4096 in
theorem closedp211 : fullPool p211 := by decide
set_option maxRecDepth 4096 in
theorem closedp212 : fullPool p212 := by decide
set_option maxRecDepth 4096 in
theorem closedp213 : fullPool p213 := by decide
set_option maxRecDepth 4096 in
theorem closedp214 : fullPool p214 := by decide
set_option maxRecDepth 4096 in
theorem closedp215 : fullPool p215 := by decide
set_option maxRecDepth 4096 in
theorem closedp216 : fullPool p216 := by decide
set_option maxRecDepth 4096 in
theorem closedp217 : fullPool p217 := by decide
set_option maxRecDepth 4096 in
theorem closedp218 : fullPool p218 := by decide
set_option maxRecDepth 4096 in
theorem closedp219 : fullPool p219 := by decide
set_option maxRecDepth 4096 in
theorem closedp227 : fullPool p227 := by decide
set_option maxRecDepth 4096 in
theorem closedp23 : fullPool p23 := by decide
set_option maxRecDepth 4096 in
theorem closedp231 : fullPool p231 := by decide
set_option maxRecDepth 4096 in
theorem closedp232 : fullPool p232 := by decide
set_option maxRecDepth 4096 in
theorem closedp234 : fullPool p234 := by decide
set_option maxRecDepth 4096 in
theorem closedp24 : fullPool p24 := by decide
set_option maxRecDepth 4096 in
theorem closedp240 : fullPool p240 := by decide
set_option maxRecDepth 4096 in
theorem closedp242 : fullPool p242 := by decide
set_option maxRecDepth 4096 in
theorem closedp243 : fullPool p243 := by decide
set_option maxRecDepth 4096 in
theorem closedp244 : fullPool p244 := by decide
set_option maxRecDepth 4096 in
theorem closedp245 : fullPool p245 := by decide
set_option maxRecDepth 4096 in
theorem closedp246 : fullPool p246 := by decide
set_option maxRecDepth 4096 in
theorem closedp247 : fullPool p247 := by decide
set_option maxRecDepth 4096 in
theorem closedp248 : fullPool p248 := by decide
set_option maxRecDepth 4096 in
theorem closedp249 : fullPool p249 := by decide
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
theorem closedp258 : fullPool p258 := by decide
set_option maxRecDepth 4096 in
theorem closedp259 : fullPool p259 := by decide
set_option maxRecDepth 4096 in
theorem closedp26 : fullPool p26 := by decide
set_option maxRecDepth 4096 in
theorem closedp269 : fullPool p269 := by decide
set_option maxRecDepth 4096 in
theorem closedp27 : fullPool p27 := by decide
set_option maxRecDepth 4096 in
theorem closedp270 : fullPool p270 := by decide
set_option maxRecDepth 4096 in
theorem closedp29 : fullPool p29 := by decide
set_option maxRecDepth 4096 in
theorem closedp316 : fullPool p316 := by decide
set_option maxRecDepth 4096 in
theorem closedp318 : fullPool p318 := by decide
set_option maxRecDepth 4096 in
theorem closedp32 : fullPool p32 := by decide
set_option maxRecDepth 4096 in
theorem closedp321 : fullPool p321 := by decide
set_option maxRecDepth 4096 in
theorem closedp322 : fullPool p322 := by decide
set_option maxRecDepth 4096 in
theorem closedp323 : fullPool p323 := by decide
set_option maxRecDepth 4096 in
theorem closedp324 : fullPool p324 := by decide
set_option maxRecDepth 4096 in
theorem closedp326 : fullPool p326 := by decide
set_option maxRecDepth 4096 in
theorem closedp327 : fullPool p327 := by decide
set_option maxRecDepth 4096 in
theorem closedp328 : fullPool p328 := by decide
set_option maxRecDepth 4096 in
theorem closedp33 : fullPool p33 := by decide
set_option maxRecDepth 4096 in
theorem closedp330 : fullPool p330 := by decide
set_option maxRecDepth 4096 in
theorem closedp340 : fullPool p340 := by decide
set_option maxRecDepth 4096 in
theorem closedp343 : fullPool p343 := by decide
set_option maxRecDepth 4096 in
theorem closedp345 : fullPool p345 := by decide
set_option maxRecDepth 4096 in
theorem closedp35 : fullPool p35 := by decide
set_option maxRecDepth 4096 in
theorem closedp352 : fullPool p352 := by decide
set_option maxRecDepth 4096 in
theorem closedp359 : fullPool p359 := by decide
set_option maxRecDepth 4096 in
theorem closedp36 : fullPool p36 := by decide
set_option maxRecDepth 4096 in
theorem closedp371 : fullPool p371 := by decide
set_option maxRecDepth 4096 in
theorem closedp373 : fullPool p373 := by decide
set_option maxRecDepth 4096 in
theorem closedp374 : fullPool p374 := by decide
set_option maxRecDepth 4096 in
theorem closedp377 : fullPool p377 := by decide
set_option maxRecDepth 4096 in
theorem closedp38 : fullPool p38 := by decide
set_option maxRecDepth 4096 in
theorem closedp380 : fullPool p380 := by decide
set_option maxRecDepth 4096 in
theorem closedp382 : fullPool p382 := by decide
set_option maxRecDepth 4096 in
theorem closedp384 : fullPool p384 := by decide
set_option maxRecDepth 4096 in
theorem closedp388 : fullPool p388 := by decide
set_option maxRecDepth 4096 in
theorem closedp390 : fullPool p390 := by decide
set_option maxRecDepth 4096 in
theorem closedp392 : fullPool p392 := by decide
set_option maxRecDepth 4096 in
theorem closedp393 : fullPool p393 := by decide
set_option maxRecDepth 4096 in
theorem closedp395 : fullPool p395 := by decide
set_option maxRecDepth 4096 in
theorem closedp396 : fullPool p396 := by decide
set_option maxRecDepth 4096 in
theorem closedp397 : fullPool p397 := by decide
set_option maxRecDepth 4096 in
theorem closedp399 : fullPool p399 := by decide
set_option maxRecDepth 4096 in
theorem closedp400 : fullPool p400 := by decide
set_option maxRecDepth 4096 in
theorem closedp401 : fullPool p401 := by decide
set_option maxRecDepth 4096 in
theorem closedp403 : fullPool p403 := by decide
set_option maxRecDepth 4096 in
theorem closedp408 : fullPool p408 := by decide
set_option maxRecDepth 4096 in
theorem closedp41 : fullPool p41 := by decide
set_option maxRecDepth 4096 in
theorem closedp410 : fullPool p410 := by decide
set_option maxRecDepth 4096 in
theorem closedp412 : fullPool p412 := by decide
set_option maxRecDepth 4096 in
theorem closedp414 : fullPool p414 := by decide
set_option maxRecDepth 4096 in
theorem closedp415 : fullPool p415 := by decide
set_option maxRecDepth 4096 in
theorem closedp416 : fullPool p416 := by decide
set_option maxRecDepth 4096 in
theorem closedp417 : fullPool p417 := by decide
set_option maxRecDepth 4096 in
theorem closedp419 : fullPool p419 := by decide
set_option maxRecDepth 4096 in
theorem closedp42 : fullPool p42 := by decide
set_option maxRecDepth 4096 in
theorem closedp420 : fullPool p420 := by decide
set_option maxRecDepth 4096 in
theorem closedp425 : fullPool p425 := by decide
set_option maxRecDepth 4096 in
theorem closedp426 : fullPool p426 := by decide
set_option maxRecDepth 4096 in
theorem closedp427 : fullPool p427 := by decide
set_option maxRecDepth 4096 in
theorem closedp428 : fullPool p428 := by decide
set_option maxRecDepth 4096 in
theorem closedp430 : fullPool p430 := by decide
set_option maxRecDepth 4096 in
theorem closedp431 : fullPool p431 := by decide
set_option maxRecDepth 4096 in
theorem closedp435 : fullPool p435 := by decide
set_option maxRecDepth 4096 in
theorem closedp436 : fullPool p436 := by decide
set_option maxRecDepth 4096 in
theorem closedp439 : fullPool p439 := by decide
set_option maxRecDepth 4096 in
theorem closedp44 : fullPool p44 := by decide
set_option maxRecDepth 4096 in
theorem closedp440 : fullPool p440 := by decide
set_option maxRecDepth 4096 in
theorem closedp441 : fullPool p441 := by decide
set_option maxRecDepth 4096 in
theorem closedp442 : fullPool p442 := by decide
set_option maxRecDepth 4096 in
theorem closedp448 : fullPool p448 := by decide
set_option maxRecDepth 4096 in
theorem closedp449 : fullPool p449 := by decide
set_option maxRecDepth 4096 in
theorem closedp45 : fullPool p45 := by decide
set_option maxRecDepth 4096 in
theorem closedp456 : fullPool p456 := by decide
set_option maxRecDepth 4096 in
theorem closedp457 : fullPool p457 := by decide
set_option maxRecDepth 4096 in
theorem closedp460 : fullPool p460 := by decide
set_option maxRecDepth 4096 in
theorem closedp461 : fullPool p461 := by decide
set_option maxRecDepth 4096 in
theorem closedp462 : fullPool p462 := by decide
set_option maxRecDepth 4096 in
theorem closedp463 : fullPool p463 := by decide
set_option maxRecDepth 4096 in
theorem closedp468 : fullPool p468 := by decide
set_option maxRecDepth 4096 in
theorem closedp476 : fullPool p476 := by decide
set_option maxRecDepth 4096 in
theorem closedp478 : fullPool p478 := by decide
set_option maxRecDepth 4096 in
theorem closedp480 : fullPool p480 := by decide
set_option maxRecDepth 4096 in
theorem closedp481 : fullPool p481 := by decide
set_option maxRecDepth 4096 in
theorem closedp482 : fullPool p482 := by decide
set_option maxRecDepth 4096 in
theorem closedp484 : fullPool p484 := by decide
set_option maxRecDepth 4096 in
theorem closedp485 : fullPool p485 := by decide
set_option maxRecDepth 4096 in
theorem closedp486 : fullPool p486 := by decide
set_option maxRecDepth 4096 in
theorem closedp487 : fullPool p487 := by decide
set_option maxRecDepth 4096 in
theorem closedp488 : fullPool p488 := by decide
set_option maxRecDepth 4096 in
theorem closedp490 : fullPool p490 := by decide
set_option maxRecDepth 4096 in
theorem closedp492 : fullPool p492 := by decide
set_option maxRecDepth 4096 in
theorem closedp5 : fullPool p5 := by decide
set_option maxRecDepth 4096 in
theorem closedp501 : fullPool p501 := by decide
set_option maxRecDepth 4096 in
theorem closedp502 : fullPool p502 := by decide
set_option maxRecDepth 4096 in
theorem closedp504 : fullPool p504 := by decide
set_option maxRecDepth 4096 in
theorem closedp523 : fullPool p523 := by decide
set_option maxRecDepth 4096 in
theorem closedp524 : fullPool p524 := by decide
set_option maxRecDepth 4096 in
theorem closedp527 : fullPool p527 := by decide
set_option maxRecDepth 4096 in
theorem closedp531 : fullPool p531 := by decide
set_option maxRecDepth 4096 in
theorem closedp533 : fullPool p533 := by decide
set_option maxRecDepth 4096 in
theorem closedp534 : fullPool p534 := by decide
set_option maxRecDepth 4096 in
theorem closedp535 : fullPool p535 := by decide
set_option maxRecDepth 4096 in
theorem closedp536 : fullPool p536 := by decide
set_option maxRecDepth 4096 in
theorem closedp549 : fullPool p549 := by decide
set_option maxRecDepth 4096 in
theorem closedp551 : fullPool p551 := by decide
set_option maxRecDepth 4096 in
theorem closedp553 : fullPool p553 := by decide
set_option maxRecDepth 4096 in
theorem closedp557 : fullPool p557 := by decide
set_option maxRecDepth 4096 in
theorem closedp558 : fullPool p558 := by decide
set_option maxRecDepth 4096 in
theorem closedp559 : fullPool p559 := by decide
set_option maxRecDepth 4096 in
theorem closedp560 : fullPool p560 := by decide
set_option maxRecDepth 4096 in
theorem closedp561 : fullPool p561 := by decide
set_option maxRecDepth 4096 in
theorem closedp562 : fullPool p562 := by decide
set_option maxRecDepth 4096 in
theorem closedp570 : fullPool p570 := by decide
set_option maxRecDepth 4096 in
theorem closedp574 : fullPool p574 := by decide
set_option maxRecDepth 4096 in
theorem closedp575 : fullPool p575 := by decide
set_option maxRecDepth 4096 in
theorem closedp577 : fullPool p577 := by decide
set_option maxRecDepth 4096 in
theorem closedp59 : fullPool p59 := by decide
set_option maxRecDepth 4096 in
theorem closedp598 : fullPool p598 := by decide
set_option maxRecDepth 4096 in
theorem closedp599 : fullPool p599 := by decide
set_option maxRecDepth 4096 in
theorem closedp6 : fullPool p6 := by decide
set_option maxRecDepth 4096 in
theorem closedp600 : fullPool p600 := by decide
set_option maxRecDepth 4096 in
theorem closedp601 : fullPool p601 := by decide
set_option maxRecDepth 4096 in
theorem closedp602 : fullPool p602 := by decide
set_option maxRecDepth 4096 in
theorem closedp603 : fullPool p603 := by decide
set_option maxRecDepth 4096 in
theorem closedp604 : fullPool p604 := by decide
set_option maxRecDepth 4096 in
theorem closedp608 : fullPool p608 := by decide
set_option maxRecDepth 4096 in
theorem closedp609 : fullPool p609 := by decide
set_option maxRecDepth 4096 in
theorem closedp614 : fullPool p614 := by decide
set_option maxRecDepth 4096 in
theorem closedp615 : fullPool p615 := by decide
set_option maxRecDepth 4096 in
theorem closedp62 : fullPool p62 := by decide
set_option maxRecDepth 4096 in
theorem closedp620 : fullPool p620 := by decide
set_option maxRecDepth 4096 in
theorem closedp622 : fullPool p622 := by decide
set_option maxRecDepth 4096 in
theorem closedp623 : fullPool p623 := by decide
set_option maxRecDepth 4096 in
theorem closedp625 : fullPool p625 := by decide
set_option maxRecDepth 4096 in
theorem closedp626 : fullPool p626 := by decide
set_option maxRecDepth 4096 in
theorem closedp628 : fullPool p628 := by decide
set_option maxRecDepth 4096 in
theorem closedp632 : fullPool p632 := by decide
set_option maxRecDepth 4096 in
theorem closedp635 : fullPool p635 := by decide
set_option maxRecDepth 4096 in
theorem closedp639 : fullPool p639 := by decide
set_option maxRecDepth 4096 in
theorem closedp64 : fullPool p64 := by decide
set_option maxRecDepth 4096 in
theorem closedp640 : fullPool p640 := by decide
set_option maxRecDepth 4096 in
theorem closedp644 : fullPool p644 := by decide
set_option maxRecDepth 4096 in
theorem closedp647 : fullPool p647 := by decide
set_option maxRecDepth 4096 in
theorem closedp648 : fullPool p648 := by decide
set_option maxRecDepth 4096 in
theorem closedp649 : fullPool p649 := by decide
set_option maxRecDepth 4096 in
theorem closedp65 : fullPool p65 := by decide
set_option maxRecDepth 4096 in
theorem closedp655 : fullPool p655 := by decide
set_option maxRecDepth 4096 in
theorem closedp656 : fullPool p656 := by decide
set_option maxRecDepth 4096 in
theorem closedp658 : fullPool p658 := by decide
set_option maxRecDepth 4096 in
theorem closedp66 : fullPool p66 := by decide
set_option maxRecDepth 4096 in
theorem closedp664 : fullPool p664 := by decide
set_option maxRecDepth 4096 in
theorem closedp666 : fullPool p666 := by decide
set_option maxRecDepth 4096 in
theorem closedp667 : fullPool p667 := by decide
set_option maxRecDepth 4096 in
theorem closedp67 : fullPool p67 := by decide
set_option maxRecDepth 4096 in
theorem closedp670 : fullPool p670 := by decide
set_option maxRecDepth 4096 in
theorem closedp671 : fullPool p671 := by decide
set_option maxRecDepth 4096 in
theorem closedp674 : fullPool p674 := by decide
set_option maxRecDepth 4096 in
theorem closedp677 : fullPool p677 := by decide
set_option maxRecDepth 4096 in
theorem closedp679 : fullPool p679 := by decide
set_option maxRecDepth 4096 in
theorem closedp68 : fullPool p68 := by decide
set_option maxRecDepth 4096 in
theorem closedp680 : fullPool p680 := by decide
set_option maxRecDepth 4096 in
theorem closedp685 : fullPool p685 := by decide
set_option maxRecDepth 4096 in
theorem closedp686 : fullPool p686 := by decide
set_option maxRecDepth 4096 in
theorem closedp687 : fullPool p687 := by decide
set_option maxRecDepth 4096 in
theorem closedp688 : fullPool p688 := by decide
set_option maxRecDepth 4096 in
theorem closedp689 : fullPool p689 := by decide
set_option maxRecDepth 4096 in
theorem closedp69 : fullPool p69 := by decide
set_option maxRecDepth 4096 in
theorem closedp690 : fullPool p690 := by decide
set_option maxRecDepth 4096 in
theorem closedp691 : fullPool p691 := by decide
set_option maxRecDepth 4096 in
theorem closedp692 : fullPool p692 := by decide
set_option maxRecDepth 4096 in
theorem closedp693 : fullPool p693 := by decide
set_option maxRecDepth 4096 in
theorem closedp694 : fullPool p694 := by decide
set_option maxRecDepth 4096 in
theorem closedp695 : fullPool p695 := by decide
set_option maxRecDepth 4096 in
theorem closedp696 : fullPool p696 := by decide
set_option maxRecDepth 4096 in
theorem closedp7 : fullPool p7 := by decide
set_option maxRecDepth 4096 in
theorem closedp70 : fullPool p70 := by decide
set_option maxRecDepth 4096 in
theorem closedp702 : fullPool p702 := by decide
set_option maxRecDepth 4096 in
theorem closedp705 : fullPool p705 := by decide
set_option maxRecDepth 4096 in
theorem closedp707 : fullPool p707 := by decide
set_option maxRecDepth 4096 in
theorem closedp71 : fullPool p71 := by decide
set_option maxRecDepth 4096 in
theorem closedp716 : fullPool p716 := by decide
set_option maxRecDepth 4096 in
theorem closedp717 : fullPool p717 := by decide
set_option maxRecDepth 4096 in
theorem closedp719 : fullPool p719 := by decide
set_option maxRecDepth 4096 in
theorem closedp72 : fullPool p72 := by decide
set_option maxRecDepth 4096 in
theorem closedp723 : fullPool p723 := by decide
set_option maxRecDepth 4096 in
theorem closedp73 : fullPool p73 := by decide
set_option maxRecDepth 4096 in
theorem closedp731 : fullPool p731 := by decide
set_option maxRecDepth 4096 in
theorem closedp733 : fullPool p733 := by decide
set_option maxRecDepth 4096 in
theorem closedp74 : fullPool p74 := by decide
set_option maxRecDepth 4096 in
theorem closedp748 : fullPool p748 := by decide
set_option maxRecDepth 4096 in
theorem closedp78 : fullPool p78 := by decide
set_option maxRecDepth 4096 in
theorem closedp8 : fullPool p8 := by decide
set_option maxRecDepth 4096 in
theorem closedp80 : fullPool p80 := by decide
set_option maxRecDepth 4096 in
theorem closedp83 : fullPool p83 := by decide
set_option maxRecDepth 4096 in
theorem closedp84 : fullPool p84 := by decide
set_option maxRecDepth 4096 in
theorem closedp85 : fullPool p85 := by decide
set_option maxRecDepth 4096 in
theorem closedp87 : fullPool p87 := by decide
set_option maxRecDepth 4096 in
theorem closedp88 : fullPool p88 := by decide
set_option maxRecDepth 4096 in
theorem closedp89 : fullPool p89 := by decide
set_option maxRecDepth 4096 in
theorem closedp9 : fullPool p9 := by decide
set_option maxRecDepth 4096 in
theorem closedp91 : fullPool p91 := by decide
set_option maxRecDepth 4096 in
theorem closedp93 : fullPool p93 := by decide
set_option maxRecDepth 4096 in
theorem closedp97 : fullPool p97 := by decide
set_option maxRecDepth 4096 in
theorem closedp98 : fullPool p98 := by decide
set_option maxRecDepth 4096 in
theorem closedp99 : fullPool p99 := by decide
set_option maxRecDepth 4096 in
theorem r0 : lower p0 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r1 : lower p1 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r2 : lower p2 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r3 : lower p3 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4 : lower p4 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r5 : lower p5 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r6 : lower p6 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp5 (by decide) (by decide) (by decide) (by decide) (by decide) r5
set_option maxRecDepth 4096 in
theorem r7 : lower p7 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r8 : lower p8 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp7 (by decide) (by decide) (by decide) (by decide) (by decide) r7
set_option maxRecDepth 4096 in
theorem r9 : lower p9 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r10 : lower p10 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r11 : lower p11 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r12 : lower p12 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp11 (by decide) (by decide) (by decide) (by decide) (by decide) r11
set_option maxRecDepth 4096 in
theorem r13 : lower p13 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r14 : lower p14 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp13 (by decide) (by decide) (by decide) (by decide) (by decide) r13
set_option maxRecDepth 4096 in
theorem r15 : lower p15 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r16 : lower p16 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp15 (by decide) (by decide) (by decide) (by decide) (by decide) r15
set_option maxRecDepth 4096 in
theorem r27 : lower p23 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r28 : lower p24 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r29 : lower p25 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r30 : lower p26 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r31 : lower p27 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp26 (by decide) (by decide) (by decide) (by decide) (by decide) r30
set_option maxRecDepth 4096 in
theorem r34 : lower p29 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r35 : lower p30 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp29 (by decide) (by decide) (by decide) (by decide) (by decide) r34
set_option maxRecDepth 4096 in
theorem r36 : lower p31 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r37 : lower p32 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r38 : lower p33 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp32 (by decide) (by decide) (by decide) (by decide) (by decide) r37
set_option maxRecDepth 4096 in
theorem r41 : lower p35 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r42 : lower p36 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r44 : lower p38 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r45 : lower p39 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r46 : lower p40 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r47 : lower p41 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r48 : lower p42 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r50 : lower p44 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp1 (by decide) (by decide) (by decide) (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem s18 : lower p17 18284823 4 := by
  exact mapRule move0 closedp8 (by decide) (by decide) r8
set_option maxRecDepth 4096 in
theorem s19 : lower p18 18284823 4 := by
  exact mapRule move0 closedp9 (by decide) (by decide) r9
set_option maxRecDepth 4096 in
theorem s20 : lower p19 18284823 4 := by
  exact mapRule move0 closedp10 (by decide) (by decide) r10
set_option maxRecDepth 4096 in
theorem s22 : lower p20 18284823 4 := by
  exact mapRule move0 closedp12 (by decide) (by decide) r12
set_option maxRecDepth 4096 in
theorem s24 : lower p21 18284823 4 := by
  exact mapRule move0 closedp14 (by decide) (by decide) r14
set_option maxRecDepth 4096 in
theorem s26 : lower p22 18284823 4 := by
  exact mapRule move0 closedp16 (by decide) (by decide) r16
set_option maxRecDepth 4096 in
theorem s33 : lower p28 18284823 4 := by
  exact mapRule move0 closedp27 (by decide) (by decide) r31
set_option maxRecDepth 4096 in
theorem s40 : lower p34 18284823 4 := by
  exact mapRule move0 closedp33 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem s43 : lower p37 18284823 4 := by
  exact mapRule move0 closedp36 (by decide) (by decide) r42
set_option maxRecDepth 4096 in
theorem s49 : lower p43 18284823 4 := by
  exact mapRule move0 closedp42 (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem r51 : lower p45 18284823 5 := by
  apply branch [p0,p2,p3,p4,p6,p8,p9,p10,p12,p14,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p27,p28,p30,p31,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44] (by decide) (by decide) (by decide)
  exact (consLower r0 (consLower r2 (consLower r3 (consLower r4 (consLower r6 (consLower r8 (consLower r9 (consLower r10 (consLower r12 (consLower r14 (consLower r16 (consLower s18 (consLower s19 (consLower s20 (consLower s22 (consLower s24 (consLower s26 (consLower r27 (consLower r28 (consLower r29 (consLower r31 (consLower s33 (consLower r35 (consLower r36 (consLower r38 (consLower s40 (consLower r41 (consLower r42 (consLower s43 (consLower r44 (consLower r45 (consLower r46 (consLower r47 (consLower r48 (consLower s49 (consLower r50 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r88 : lower p59 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r89 : lower p60 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r90 : lower p61 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r91 : lower p62 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r92 : lower p63 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp62 (by decide) (by decide) (by decide) (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem r93 : lower p64 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r94 : lower p65 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r95 : lower p66 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r96 : lower p67 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp66 (by decide) (by decide) (by decide) (by decide) (by decide) r95
set_option maxRecDepth 4096 in
theorem r97 : lower p68 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r98 : lower p69 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r99 : lower p70 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp69 (by decide) (by decide) (by decide) (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r100 : lower p71 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r101 : lower p72 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r102 : lower p73 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r103 : lower p74 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp73 (by decide) (by decide) (by decide) (by decide) (by decide) r102
set_option maxRecDepth 4096 in
theorem r115 : lower p83 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r116 : lower p84 18284823 4 := by
  exact mapRule (pos 2 false) closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r117 : lower p85 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r118 : lower p86 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r119 : lower p87 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r120 : lower p88 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r123 : lower p91 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r124 : lower p92 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r125 : lower p93 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r126 : lower p94 18284823 4 := by
  exact mapRule (pos 2 false) closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r127 : lower p95 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp62 (by decide) (by decide) (by decide) (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem r128 : lower p96 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp62 (by decide) (by decide) (by decide) (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem r129 : lower p97 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r130 : lower p98 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r133 : lower p101 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp62 (by decide) (by decide) (by decide) (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem r134 : lower p102 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r135 : lower p103 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp102 (by decide) (by decide) (by decide) (by decide) (by decide) r134
set_option maxRecDepth 4096 in
theorem r138 : lower p105 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r139 : lower p106 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp105 (by decide) (by decide) (by decide) (by decide) (by decide) r138
set_option maxRecDepth 4096 in
theorem r140 : lower p107 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r141 : lower p108 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r143 : lower p110 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s54 : lower p46 18284823 4 := by
  exact mapRule move1 closedp6 (by decide) (by decide) r6
set_option maxRecDepth 4096 in
theorem s105 : lower p75 18284823 4 := by
  exact mapRule move0 closedp65 (by decide) (by decide) r94
set_option maxRecDepth 4096 in
theorem s107 : lower p76 18284823 4 := by
  exact mapRule move0 closedp67 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem s108 : lower p77 18284823 4 := by
  exact mapRule move0 closedp68 (by decide) (by decide) r97
set_option maxRecDepth 4096 in
theorem s110 : lower p79 18284823 4 := by
  exact mapRule move0 closedp70 (by decide) (by decide) r99
set_option maxRecDepth 4096 in
theorem s112 : lower p81 18284823 4 := by
  exact mapRule move0 closedp72 (by decide) (by decide) r101
set_option maxRecDepth 4096 in
theorem s114 : lower p82 18284823 4 := by
  exact mapRule move0 closedp74 (by decide) (by decide) r103
set_option maxRecDepth 4096 in
theorem s122 : lower p90 18284823 4 := by
  exact mapRule move0 closedp88 (by decide) (by decide) r120
set_option maxRecDepth 4096 in
theorem s132 : lower p100 18284823 4 := by
  exact mapRule move0 closedp98 (by decide) (by decide) r130
set_option maxRecDepth 4096 in
theorem s137 : lower p104 18284823 4 := by
  exact mapRule move0 closedp103 (by decide) (by decide) r135
set_option maxRecDepth 4096 in
theorem s142 : lower p109 18284823 4 := by
  exact mapRule move0 closedp108 (by decide) (by decide) r141
set_option maxRecDepth 4096 in
theorem r144 : lower p111 18284823 5 := by
  apply branch [p60,p4,p46,p61,p63,p65,p67,p68,p70,p72,p74,p75,p76,p77,p79,p81,p82,p84,p85,p86,p88,p90,p92,p94,p95,p96,p98,p100,p101,p103,p104,p106,p107,p108,p109,p110] (by decide) (by decide) (by decide)
  exact (consLower r89 (consLower r4 (consLower s54 (consLower r90 (consLower r92 (consLower r94 (consLower r96 (consLower r97 (consLower r99 (consLower r101 (consLower r103 (consLower s105 (consLower s107 (consLower s108 (consLower s110 (consLower s112 (consLower s114 (consLower r116 (consLower r117 (consLower r118 (consLower r120 (consLower s122 (consLower r124 (consLower r126 (consLower r127 (consLower r128 (consLower r130 (consLower s132 (consLower r133 (consLower r135 (consLower s137 (consLower r139 (consLower r140 (consLower r141 (consLower s142 (consLower r143 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r191 : lower p128 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r192 : lower p129 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r193 : lower p130 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r194 : lower p131 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r195 : lower p132 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r196 : lower p133 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp132 (by decide) (by decide) (by decide) (by decide) (by decide) r195
set_option maxRecDepth 4096 in
theorem r199 : lower p135 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r200 : lower p136 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r201 : lower p137 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r202 : lower p138 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r203 : lower p139 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp138 (by decide) (by decide) (by decide) (by decide) (by decide) r202
set_option maxRecDepth 4096 in
theorem r204 : lower p140 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r205 : lower p141 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp140 (by decide) (by decide) (by decide) (by decide) (by decide) r204
set_option maxRecDepth 4096 in
theorem r206 : lower p142 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r207 : lower p143 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp142 (by decide) (by decide) (by decide) (by decide) (by decide) r206
set_option maxRecDepth 4096 in
theorem r208 : lower p144 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r209 : lower p145 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r220 : lower p153 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r221 : lower p154 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp153 (by decide) (by decide) (by decide) (by decide) (by decide) r220
set_option maxRecDepth 4096 in
theorem s222 : lower p155 387389207 4 := by
  exact mapRule move2 closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r223 : lower p156 18284823 4 := by
  exact mapRule (pos 3 false) closedp155 (by decide) (by decide) s222
set_option maxRecDepth 4096 in
theorem r226 : lower p159 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r227 : lower p160 18284823 4 := by
  exact mapRule (pos 3 false) closedp155 (by decide) (by decide) s222
set_option maxRecDepth 4096 in
theorem r229 : lower p162 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r231 : lower p164 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r232 : lower p165 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp64 (by decide) (by decide) (by decide) (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem s56 : lower p47 18284823 4 := by
  exact mapRule move1 closedp9 (by decide) (by decide) r9
set_option maxRecDepth 4096 in
theorem s147 : lower p112 18284823 4 := by
  exact mapRule move1 closedp67 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem s187 : lower p125 18284823 4 := by
  exact mapRule move3 closedp9 (by decide) (by decide) r9
set_option maxRecDepth 4096 in
theorem s188 : lower p126 18284823 4 := by
  exact mapRule move4 closedp65 (by decide) (by decide) r94
set_option maxRecDepth 4096 in
theorem s190 : lower p127 18284823 4 := by
  exact mapRule move3 closedp67 (by decide) (by decide) r96
set_option maxRecDepth 4096 in
theorem s198 : lower p134 18284823 4 := by
  exact mapRule move4 closedp133 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s210 : lower p146 18284823 4 := by
  exact mapRule move4 closedp136 (by decide) (by decide) r200
set_option maxRecDepth 4096 in
theorem s211 : lower p147 18284823 4 := by
  exact mapRule move4 closedp137 (by decide) (by decide) r201
set_option maxRecDepth 4096 in
theorem s213 : lower p148 18284823 4 := by
  exact mapRule move4 closedp139 (by decide) (by decide) r203
set_option maxRecDepth 4096 in
theorem s215 : lower p149 18284823 4 := by
  exact mapRule move4 closedp141 (by decide) (by decide) r205
set_option maxRecDepth 4096 in
theorem s217 : lower p150 18284823 4 := by
  exact mapRule move4 closedp143 (by decide) (by decide) r207
set_option maxRecDepth 4096 in
theorem s218 : lower p151 18284823 4 := by
  exact mapRule move4 closedp144 (by decide) (by decide) r208
set_option maxRecDepth 4096 in
theorem s219 : lower p152 18284823 4 := by
  exact mapRule move4 closedp145 (by decide) (by decide) r209
set_option maxRecDepth 4096 in
theorem s225 : lower p158 18284823 4 := by
  exact mapRule move4 closedp156 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s228 : lower p161 18284823 4 := by
  exact mapRule move4 closedp160 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s230 : lower p163 18284823 4 := by
  exact mapRule move4 closedp162 (by decide) (by decide) r229
set_option maxRecDepth 4096 in
theorem s233 : lower p166 18284823 4 := by
  exact mapRule move4 closedp165 (by decide) (by decide) r232
set_option maxRecDepth 4096 in
theorem r234 : lower p167 18284823 5 := by
  apply branch [p8,p47,p65,p112,p125,p126,p127,p128,p130,p131,p133,p134,p135,p136,p137,p139,p141,p143,p144,p145,p146,p147,p148,p149,p150,p151,p152,p154,p156,p158,p159,p160,p161,p162,p163,p164,p165,p166] (by decide) (by decide) (by decide)
  exact (consLower r8 (consLower s56 (consLower r94 (consLower s147 (consLower s187 (consLower s188 (consLower s190 (consLower r191 (consLower r193 (consLower r194 (consLower r196 (consLower s198 (consLower r199 (consLower r200 (consLower r201 (consLower r203 (consLower r205 (consLower r207 (consLower r208 (consLower r209 (consLower s210 (consLower s211 (consLower s213 (consLower s215 (consLower s217 (consLower s218 (consLower s219 (consLower r221 (consLower r223 (consLower s225 (consLower r226 (consLower r227 (consLower s228 (consLower r229 (consLower s230 (consLower r231 (consLower r232 (consLower s233 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r271 : lower p181 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r272 : lower p182 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r273 : lower p183 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r274 : lower p184 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r275 : lower p185 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp184 (by decide) (by decide) (by decide) (by decide) (by decide) r274
set_option maxRecDepth 4096 in
theorem r276 : lower p186 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp69 (by decide) (by decide) (by decide) (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r277 : lower p187 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r281 : lower p190 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s109 : lower p78 387389207 3 := by
  exact mapRule move5 closedp69 (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r282 : lower p191 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp78 (by decide) (by decide) (by decide) (by decide) (by decide) s109
set_option maxRecDepth 4096 in
theorem s111 : lower p80 387389207 3 := by
  exact mapRule move5 closedp71 (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r283 : lower p192 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp80 (by decide) (by decide) (by decide) (by decide) (by decide) s111
set_option maxRecDepth 4096 in
theorem r284 : lower p193 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r285 : lower p194 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp193 (by decide) (by decide) (by decide) (by decide) (by decide) r284
set_option maxRecDepth 4096 in
theorem r286 : lower p195 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r287 : lower p196 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp195 (by decide) (by decide) (by decide) (by decide) (by decide) r286
set_option maxRecDepth 4096 in
theorem r288 : lower p197 18284823 4 := by
  exact mapRule (pos 2 false) closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r289 : lower p198 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r290 : lower p199 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r291 : lower p200 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem s121 : lower p89 387389207 3 := by
  exact mapRule move5 closedp87 (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r292 : lower p201 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp89 (by decide) (by decide) (by decide) (by decide) (by decide) s121
set_option maxRecDepth 4096 in
theorem r293 : lower p202 18284823 4 := by
  exact mapRule (pos 2 false) closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r294 : lower p203 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r295 : lower p204 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp69 (by decide) (by decide) (by decide) (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r296 : lower p205 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp69 (by decide) (by decide) (by decide) (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r297 : lower p206 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem s131 : lower p99 387389207 3 := by
  exact mapRule move5 closedp97 (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r298 : lower p207 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp99 (by decide) (by decide) (by decide) (by decide) (by decide) s131
set_option maxRecDepth 4096 in
theorem r299 : lower p208 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp69 (by decide) (by decide) (by decide) (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r300 : lower p209 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r301 : lower p210 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp209 (by decide) (by decide) (by decide) (by decide) (by decide) r300
set_option maxRecDepth 4096 in
theorem r302 : lower p211 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r303 : lower p212 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp211 (by decide) (by decide) (by decide) (by decide) (by decide) r302
set_option maxRecDepth 4096 in
theorem r304 : lower p213 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r305 : lower p214 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp213 (by decide) (by decide) (by decide) (by decide) (by decide) r304
set_option maxRecDepth 4096 in
theorem r306 : lower p215 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r307 : lower p216 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r308 : lower p217 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r309 : lower p218 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s58 : lower p48 18284823 4 := by
  exact mapRule move1 closedp12 (by decide) (by decide) r12
set_option maxRecDepth 4096 in
theorem s149 : lower p113 18284823 4 := by
  exact mapRule move1 closedp70 (by decide) (by decide) r99
set_option maxRecDepth 4096 in
theorem s239 : lower p168 18284823 4 := by
  exact mapRule move1 closedp133 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s278 : lower p188 18284823 4 := by
  exact mapRule move0 closedp137 (by decide) (by decide) r201
set_option maxRecDepth 4096 in
theorem s280 : lower p189 18284823 4 := by
  exact mapRule move6 closedp139 (by decide) (by decide) r203
set_option maxRecDepth 4096 in
theorem r310 : lower p219 18284823 5 := by
  apply branch [p10,p48,p68,p113,p181,p131,p168,p182,p183,p185,p186,p187,p188,p189,p190,p191,p192,p194,p196,p197,p198,p199,p200,p201,p202,p203,p204,p205,p206,p207,p208,p210,p212,p214,p215,p216,p217,p218] (by decide) (by decide) (by decide)
  exact (consLower r10 (consLower s58 (consLower r97 (consLower s149 (consLower r271 (consLower r194 (consLower s239 (consLower r272 (consLower r273 (consLower r275 (consLower r276 (consLower r277 (consLower s278 (consLower s280 (consLower r281 (consLower r282 (consLower r283 (consLower r285 (consLower r287 (consLower r288 (consLower r289 (consLower r290 (consLower r291 (consLower r292 (consLower r293 (consLower r294 (consLower r295 (consLower r296 (consLower r297 (consLower r298 (consLower r299 (consLower r301 (consLower r303 (consLower r305 (consLower r306 (consLower r307 (consLower r308 (consLower r309 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r349 : lower p231 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r350 : lower p232 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp231 (by decide) (by decide) (by decide) (by decide) (by decide) r349
set_option maxRecDepth 4096 in
theorem r352 : lower p234 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r361 : lower p240 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r362 : lower p241 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp240 (by decide) (by decide) (by decide) (by decide) (by decide) r361
set_option maxRecDepth 4096 in
theorem r363 : lower p242 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r364 : lower p243 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r365 : lower p244 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r366 : lower p245 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r367 : lower p246 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp245 (by decide) (by decide) (by decide) (by decide) (by decide) r366
set_option maxRecDepth 4096 in
theorem r368 : lower p247 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r369 : lower p248 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp247 (by decide) (by decide) (by decide) (by decide) (by decide) r368
set_option maxRecDepth 4096 in
theorem r370 : lower p249 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r371 : lower p250 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp249 (by decide) (by decide) (by decide) (by decide) (by decide) r370
set_option maxRecDepth 4096 in
theorem r372 : lower p251 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r373 : lower p252 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp251 (by decide) (by decide) (by decide) (by decide) (by decide) r372
set_option maxRecDepth 4096 in
theorem r374 : lower p253 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r375 : lower p254 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r376 : lower p255 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp254 (by decide) (by decide) (by decide) (by decide) (by decide) r375
set_option maxRecDepth 4096 in
theorem r377 : lower p256 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r378 : lower p257 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp256 (by decide) (by decide) (by decide) (by decide) (by decide) r377
set_option maxRecDepth 4096 in
theorem r334 : lower p227 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s379 : lower p258 387389207 3 := by
  exact mapRule move7 closedp227 (by decide) (by decide) r334
set_option maxRecDepth 4096 in
theorem r380 : lower p259 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp258 (by decide) (by decide) (by decide) (by decide) (by decide) s379
set_option maxRecDepth 4096 in
theorem r390 : lower p269 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp71 (by decide) (by decide) (by decide) (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem s60 : lower p49 18284823 4 := by
  exact mapRule move1 closedp14 (by decide) (by decide) r14
set_option maxRecDepth 4096 in
theorem s153 : lower p114 18284823 4 := by
  exact mapRule move1 closedp72 (by decide) (by decide) r101
set_option maxRecDepth 4096 in
theorem s351 : lower p233 18284823 4 := by
  exact mapRule move1 closedp232 (by decide) (by decide) r350
set_option maxRecDepth 4096 in
theorem s241 : lower p169 18284823 4 := by
  exact mapRule move8 closedp133 (by decide) (by decide) r196
set_option maxRecDepth 4096 in
theorem s354 : lower p235 18284823 4 := by
  exact mapRule move1 closedp234 (by decide) (by decide) r352
set_option maxRecDepth 4096 in
theorem s317 : lower p220 18284823 4 := by
  exact mapRule move1 closedp187 (by decide) (by decide) r277
set_option maxRecDepth 4096 in
theorem s356 : lower p236 18284823 4 := by
  exact mapRule move0 closedp141 (by decide) (by decide) r205
set_option maxRecDepth 4096 in
theorem s357 : lower p237 18284823 4 := by
  exact mapRule move6 closedp141 (by decide) (by decide) r205
set_option maxRecDepth 4096 in
theorem s358 : lower p238 18284823 4 := by
  exact mapRule move0 closedp192 (by decide) (by decide) r283
set_option maxRecDepth 4096 in
theorem s360 : lower p239 18284823 4 := by
  exact mapRule move6 closedp192 (by decide) (by decide) r283
set_option maxRecDepth 4096 in
theorem s381 : lower p260 18284823 4 := by
  exact mapRule move1 closedp244 (by decide) (by decide) r365
set_option maxRecDepth 4096 in
theorem s382 : lower p261 18284823 4 := by
  exact mapRule move1 closedp246 (by decide) (by decide) r367
set_option maxRecDepth 4096 in
theorem s383 : lower p262 18284823 4 := by
  exact mapRule move1 closedp248 (by decide) (by decide) r369
set_option maxRecDepth 4096 in
theorem s384 : lower p263 18284823 4 := by
  exact mapRule move1 closedp250 (by decide) (by decide) r371
set_option maxRecDepth 4096 in
theorem s385 : lower p264 18284823 4 := by
  exact mapRule move1 closedp252 (by decide) (by decide) r373
set_option maxRecDepth 4096 in
theorem s386 : lower p265 18284823 4 := by
  exact mapRule move1 closedp253 (by decide) (by decide) r374
set_option maxRecDepth 4096 in
theorem s387 : lower p266 18284823 4 := by
  exact mapRule move1 closedp255 (by decide) (by decide) r376
set_option maxRecDepth 4096 in
theorem s388 : lower p267 18284823 4 := by
  exact mapRule move1 closedp257 (by decide) (by decide) r378
set_option maxRecDepth 4096 in
theorem s389 : lower p268 18284823 4 := by
  exact mapRule move1 closedp259 (by decide) (by decide) r380
set_option maxRecDepth 4096 in
theorem r391 : lower p270 18284823 5 := by
  apply branch [p14,p49,p72,p114,p232,p134,p233,p169,p234,p187,p235,p220,p236,p237,p238,p239,p241,p242,p243,p244,p246,p248,p250,p252,p253,p255,p257,p259,p260,p261,p262,p263,p264,p265,p266,p267,p268,p269] (by decide) (by decide) (by decide)
  exact (consLower r14 (consLower s60 (consLower r101 (consLower s153 (consLower r350 (consLower s198 (consLower s351 (consLower s241 (consLower r352 (consLower r277 (consLower s354 (consLower s317 (consLower s356 (consLower s357 (consLower s358 (consLower s360 (consLower r362 (consLower r363 (consLower r364 (consLower r365 (consLower r367 (consLower r369 (consLower r371 (consLower r373 (consLower r374 (consLower r376 (consLower r378 (consLower r380 (consLower s381 (consLower s382 (consLower s383 (consLower s384 (consLower s385 (consLower s386 (consLower s387 (consLower s388 (consLower s389 (consLower r390 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r559 : lower p316 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r561 : lower p318 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r563 : lower p320 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r564 : lower p321 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s251 : lower p172 387389207 4 := by
  exact mapRule move5 closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r565 : lower p322 18284823 4 := by
  exact mapRule (pos 2 false) closedp172 (by decide) (by decide) s251
set_option maxRecDepth 4096 in
theorem r566 : lower p323 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r567 : lower p324 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem s253 : lower p174 387389207 4 := by
  exact mapRule move9 closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r569 : lower p326 18284823 4 := by
  exact mapRule (pos 2 false) closedp174 (by decide) (by decide) s253
set_option maxRecDepth 4096 in
theorem r570 : lower p327 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r571 : lower p328 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r573 : lower p330 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r583 : lower p340 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s68 : lower p50 18284823 4 := by
  exact mapRule move1 closedp23 (by decide) (by decide) r27
set_option maxRecDepth 4096 in
theorem s164 : lower p115 18284823 4 := by
  exact mapRule move1 closedp84 (by decide) (by decide) r116
set_option maxRecDepth 4096 in
theorem s249 : lower p170 18284823 4 := by
  exact mapRule move1 closedp145 (by decide) (by decide) r209
set_option maxRecDepth 4096 in
theorem s327 : lower p221 18284823 4 := by
  exact mapRule move1 closedp197 (by decide) (by decide) r288
set_option maxRecDepth 4096 in
theorem s406 : lower p271 18284823 4 := by
  exact mapRule move0 closedp145 (by decide) (by decide) r209
set_option maxRecDepth 4096 in
theorem s439 : lower p280 18284823 4 := by
  exact mapRule move6 closedp145 (by decide) (by decide) r209
set_option maxRecDepth 4096 in
theorem s560 : lower p317 18284823 4 := by
  exact mapRule move1 closedp316 (by decide) (by decide) r559
set_option maxRecDepth 4096 in
theorem s470 : lower p289 18284823 4 := by
  exact mapRule move0 closedp197 (by decide) (by decide) r288
set_option maxRecDepth 4096 in
theorem s502 : lower p298 18284823 4 := by
  exact mapRule move6 closedp197 (by decide) (by decide) r288
set_option maxRecDepth 4096 in
theorem s562 : lower p319 18284823 4 := by
  exact mapRule move1 closedp318 (by decide) (by decide) r561
set_option maxRecDepth 4096 in
theorem s530 : lower p307 18284823 4 := by
  exact mapRule move0 closedp242 (by decide) (by decide) r363
set_option maxRecDepth 4096 in
theorem s568 : lower p325 18284823 4 := by
  exact mapRule move0 closedp324 (by decide) (by decide) r567
set_option maxRecDepth 4096 in
theorem s572 : lower p329 18284823 4 := by
  exact mapRule move0 closedp328 (by decide) (by decide) r571
set_option maxRecDepth 4096 in
theorem s574 : lower p331 18284823 4 := by
  exact mapRule move1 closedp322 (by decide) (by decide) r565
set_option maxRecDepth 4096 in
theorem s575 : lower p332 18284823 4 := by
  exact mapRule move1 closedp323 (by decide) (by decide) r566
set_option maxRecDepth 4096 in
theorem s576 : lower p333 18284823 4 := by
  exact mapRule move1 closedp324 (by decide) (by decide) r567
set_option maxRecDepth 4096 in
theorem s577 : lower p334 18284823 4 := by
  exact mapRule move6 closedp324 (by decide) (by decide) r567
set_option maxRecDepth 4096 in
theorem s578 : lower p335 18284823 4 := by
  exact mapRule move1 closedp326 (by decide) (by decide) r569
set_option maxRecDepth 4096 in
theorem s579 : lower p336 18284823 4 := by
  exact mapRule move1 closedp327 (by decide) (by decide) r570
set_option maxRecDepth 4096 in
theorem s580 : lower p337 18284823 4 := by
  exact mapRule move1 closedp328 (by decide) (by decide) r571
set_option maxRecDepth 4096 in
theorem s581 : lower p338 18284823 4 := by
  exact mapRule move6 closedp328 (by decide) (by decide) r571
set_option maxRecDepth 4096 in
theorem s582 : lower p339 18284823 4 := by
  exact mapRule move1 closedp330 (by decide) (by decide) r573
set_option maxRecDepth 4096 in
theorem r584 : lower p341 18284823 5 := by
  apply branch [p23,p50,p84,p115,p145,p170,p197,p221,p242,p271,p316,p280,p317,p289,p318,p298,p319,p307,p320,p321,p322,p323,p324,p325,p326,p327,p328,p329,p330,p331,p332,p333,p334,p335,p336,p337,p338,p339,p340] (by decide) (by decide) (by decide)
  exact (consLower r27 (consLower s68 (consLower r116 (consLower s164 (consLower r209 (consLower s249 (consLower r288 (consLower s327 (consLower r363 (consLower s406 (consLower r559 (consLower s439 (consLower s560 (consLower s470 (consLower r561 (consLower s502 (consLower s562 (consLower s530 (consLower r563 (consLower r564 (consLower r565 (consLower r566 (consLower r567 (consLower s568 (consLower r569 (consLower r570 (consLower r571 (consLower s572 (consLower r573 (consLower s574 (consLower s575 (consLower s576 (consLower s577 (consLower s578 (consLower s579 (consLower s580 (consLower s581 (consLower s582 (consLower r583 (emptyLower 18284823 4))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r585 : lower p342 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r586 : lower p343 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r588 : lower p345 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r594 : lower p351 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r595 : lower p352 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r602 : lower p359 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s69 : lower p51 18284823 4 := by
  exact mapRule move1 closedp24 (by decide) (by decide) r28
set_option maxRecDepth 4096 in
theorem s165 : lower p116 18284823 4 := by
  exact mapRule move1 closedp85 (by decide) (by decide) r117
set_option maxRecDepth 4096 in
theorem s587 : lower p344 18284823 4 := by
  exact mapRule move10 closedp24 (by decide) (by decide) r28
set_option maxRecDepth 4096 in
theorem s250 : lower p171 18284823 4 := by
  exact mapRule move8 closedp136 (by decide) (by decide) r200
set_option maxRecDepth 4096 in
theorem s328 : lower p222 18284823 4 := by
  exact mapRule move1 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s589 : lower p346 18284823 4 := by
  exact mapRule move11 closedp24 (by decide) (by decide) r28
set_option maxRecDepth 4096 in
theorem s407 : lower p272 18284823 4 := by
  exact mapRule move12 closedp136 (by decide) (by decide) r200
set_option maxRecDepth 4096 in
theorem s440 : lower p281 18284823 4 := by
  exact mapRule move13 closedp136 (by decide) (by decide) r200
set_option maxRecDepth 4096 in
theorem s471 : lower p290 18284823 4 := by
  exact mapRule move0 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s503 : lower p299 18284823 4 := by
  exact mapRule move6 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s590 : lower p347 18284823 4 := by
  exact mapRule move0 closedp345 (by decide) (by decide) r588
set_option maxRecDepth 4096 in
theorem s531 : lower p308 18284823 4 := by
  exact mapRule move0 closedp243 (by decide) (by decide) r364
set_option maxRecDepth 4096 in
theorem s591 : lower p348 18284823 4 := by
  exact mapRule move10 closedp85 (by decide) (by decide) r117
set_option maxRecDepth 4096 in
theorem s592 : lower p349 18284823 4 := by
  exact mapRule move11 closedp85 (by decide) (by decide) r117
set_option maxRecDepth 4096 in
theorem s593 : lower p350 18284823 4 := by
  exact mapRule move10 closedp343 (by decide) (by decide) r586
set_option maxRecDepth 4096 in
theorem s596 : lower p353 18284823 4 := by
  exact mapRule move0 closedp352 (by decide) (by decide) r595
set_option maxRecDepth 4096 in
theorem s597 : lower p354 18284823 4 := by
  exact mapRule move10 closedp243 (by decide) (by decide) r364
set_option maxRecDepth 4096 in
theorem s598 : lower p355 18284823 4 := by
  exact mapRule move10 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s599 : lower p356 18284823 4 := by
  exact mapRule move11 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s600 : lower p357 18284823 4 := by
  exact mapRule move10 closedp345 (by decide) (by decide) r588
set_option maxRecDepth 4096 in
theorem s601 : lower p358 18284823 4 := by
  exact mapRule move10 closedp352 (by decide) (by decide) r595
set_option maxRecDepth 4096 in
theorem s603 : lower p360 18284823 4 := by
  exact mapRule move0 closedp359 (by decide) (by decide) r602
set_option maxRecDepth 4096 in
theorem s604 : lower p361 18284823 4 := by
  exact mapRule move14 closedp243 (by decide) (by decide) r364
set_option maxRecDepth 4096 in
theorem s605 : lower p362 18284823 4 := by
  exact mapRule move14 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s606 : lower p363 18284823 4 := by
  exact mapRule move15 closedp198 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s607 : lower p364 18284823 4 := by
  exact mapRule move14 closedp345 (by decide) (by decide) r588
set_option maxRecDepth 4096 in
theorem s608 : lower p365 18284823 4 := by
  exact mapRule move14 closedp352 (by decide) (by decide) r595
set_option maxRecDepth 4096 in
theorem s609 : lower p366 18284823 4 := by
  exact mapRule move1 closedp359 (by decide) (by decide) r602
set_option maxRecDepth 4096 in
theorem s610 : lower p367 18284823 4 := by
  exact mapRule move6 closedp359 (by decide) (by decide) r602
set_option maxRecDepth 4096 in
theorem s611 : lower p368 18284823 4 := by
  exact mapRule move10 closedp321 (by decide) (by decide) r564
set_option maxRecDepth 4096 in
theorem r612 : lower p369 18284823 5 := by
  apply branch [p342,p24,p51,p85,p116,p343,p344,p146,p171,p198,p222,p345,p243,p346,p272,p281,p290,p299,p347,p308,p321,p348,p349,p350,p351,p352,p353,p354,p355,p356,p357,p358,p359,p360,p361,p362,p363,p364,p365,p366,p367,p368] (by decide) (by decide) (by decide)
  exact (consLower r585 (consLower r28 (consLower s69 (consLower r117 (consLower s165 (consLower r586 (consLower s587 (consLower s210 (consLower s250 (consLower r289 (consLower s328 (consLower r588 (consLower r364 (consLower s589 (consLower s407 (consLower s440 (consLower s471 (consLower s503 (consLower s590 (consLower s531 (consLower r564 (consLower s591 (consLower s592 (consLower s593 (consLower r594 (consLower r595 (consLower s596 (consLower s597 (consLower s598 (consLower s599 (consLower s600 (consLower s601 (consLower r602 (consLower s603 (consLower s604 (consLower s605 (consLower s606 (consLower s607 (consLower s608 (consLower s609 (consLower s610 (consLower s611 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r613 : lower p370 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s614 : lower p371 387389207 4 := by
  exact mapRule move5 closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r615 : lower p372 18284823 4 := by
  exact mapRule (pos 2 false) closedp371 (by decide) (by decide) s614
set_option maxRecDepth 4096 in
theorem r616 : lower p373 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r617 : lower p374 18284823 4 := by
  exact mapRule (pos 2 false) closedp371 (by decide) (by decide) s614
set_option maxRecDepth 4096 in
theorem r620 : lower p377 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r622 : lower p379 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s623 : lower p380 387389207 4 := by
  exact mapRule move16 closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r624 : lower p381 18284823 4 := by
  exact mapRule (pos 2 false) closedp380 (by decide) (by decide) s623
set_option maxRecDepth 4096 in
theorem r625 : lower p382 18284823 4 := by
  exact mapRule (pos 2 false) closedp380 (by decide) (by decide) s623
set_option maxRecDepth 4096 in
theorem r627 : lower p384 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r629 : lower p386 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r630 : lower p387 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r631 : lower p388 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r633 : lower p390 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r634 : lower p391 18284823 4 := by
  exact mapRule (pos 2 false) closedp390 (by decide) (by decide) r633
set_option maxRecDepth 4096 in
theorem r635 : lower p392 18284823 4 := by
  exact mapRule (pos 2 false) closedp172 (by decide) (by decide) s251
set_option maxRecDepth 4096 in
theorem r636 : lower p393 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r638 : lower p395 18284823 4 := by
  exact mapRule (pos 2 false) closedp393 (by decide) (by decide) r636
set_option maxRecDepth 4096 in
theorem r639 : lower p396 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r640 : lower p397 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r642 : lower p399 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s70 : lower p52 18284823 4 := by
  exact mapRule move1 closedp35 (by decide) (by decide) r41
set_option maxRecDepth 4096 in
theorem s166 : lower p117 18284823 4 := by
  exact mapRule move1 closedp101 (by decide) (by decide) r133
set_option maxRecDepth 4096 in
theorem s252 : lower p173 18284823 4 := by
  exact mapRule move1 closedp156 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s329 : lower p223 18284823 4 := by
  exact mapRule move1 closedp208 (by decide) (by decide) r299
set_option maxRecDepth 4096 in
theorem s618 : lower p375 18284823 4 := by
  exact mapRule move0 closedp373 (by decide) (by decide) r616
set_option maxRecDepth 4096 in
theorem s408 : lower p273 18284823 4 := by
  exact mapRule move12 closedp137 (by decide) (by decide) r201
set_option maxRecDepth 4096 in
theorem s441 : lower p282 18284823 4 := by
  exact mapRule move6 closedp156 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s472 : lower p291 18284823 4 := by
  exact mapRule move0 closedp199 (by decide) (by decide) r290
set_option maxRecDepth 4096 in
theorem s504 : lower p300 18284823 4 := by
  exact mapRule move6 closedp208 (by decide) (by decide) r299
set_option maxRecDepth 4096 in
theorem s619 : lower p376 18284823 4 := by
  exact mapRule move0 closedp374 (by decide) (by decide) r617
set_option maxRecDepth 4096 in
theorem s532 : lower p309 18284823 4 := by
  exact mapRule move0 closedp244 (by decide) (by decide) r365
set_option maxRecDepth 4096 in
theorem s621 : lower p378 18284823 4 := by
  exact mapRule move0 closedp377 (by decide) (by decide) r620
set_option maxRecDepth 4096 in
theorem s626 : lower p383 18284823 4 := by
  exact mapRule move0 closedp382 (by decide) (by decide) r625
set_option maxRecDepth 4096 in
theorem s628 : lower p385 18284823 4 := by
  exact mapRule move0 closedp384 (by decide) (by decide) r627
set_option maxRecDepth 4096 in
theorem s632 : lower p389 18284823 4 := by
  exact mapRule move0 closedp388 (by decide) (by decide) r631
set_option maxRecDepth 4096 in
theorem s637 : lower p394 18284823 4 := by
  exact mapRule move0 closedp392 (by decide) (by decide) r635
set_option maxRecDepth 4096 in
theorem s641 : lower p398 18284823 4 := by
  exact mapRule move0 closedp397 (by decide) (by decide) r640
set_option maxRecDepth 4096 in
theorem r643 : lower p400 18284823 5 := by
  apply branch [p370,p25,p52,p86,p117,p372,p373,p147,p173,p199,p223,p374,p244,p375,p273,p282,p291,p300,p376,p309,p322,p354,p377,p378,p379,p381,p382,p383,p384,p385,p386,p387,p388,p389,p391,p392,p394,p395,p396,p397,p398,p399] (by decide) (by decide) (by decide)
  exact (consLower r613 (consLower r29 (consLower s70 (consLower r118 (consLower s166 (consLower r615 (consLower r616 (consLower s211 (consLower s252 (consLower r290 (consLower s329 (consLower r617 (consLower r365 (consLower s618 (consLower s408 (consLower s441 (consLower s472 (consLower s504 (consLower s619 (consLower s532 (consLower r565 (consLower s597 (consLower r620 (consLower s621 (consLower r622 (consLower r624 (consLower r625 (consLower s626 (consLower r627 (consLower s628 (consLower r629 (consLower r630 (consLower r631 (consLower s632 (consLower r634 (consLower r635 (consLower s637 (consLower r638 (consLower r639 (consLower r640 (consLower s641 (consLower r642 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r644 : lower p401 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r645 : lower p402 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp401 (by decide) (by decide) (by decide) (by decide) (by decide) r644
set_option maxRecDepth 4096 in
theorem r646 : lower p403 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r647 : lower p404 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp403 (by decide) (by decide) (by decide) (by decide) (by decide) r646
set_option maxRecDepth 4096 in
theorem r648 : lower p405 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r649 : lower p406 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r650 : lower p407 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r651 : lower p408 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r652 : lower p409 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp408 (by decide) (by decide) (by decide) (by decide) (by decide) r651
set_option maxRecDepth 4096 in
theorem r653 : lower p410 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r654 : lower p411 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp410 (by decide) (by decide) (by decide) (by decide) (by decide) r653
set_option maxRecDepth 4096 in
theorem r655 : lower p412 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r656 : lower p413 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp412 (by decide) (by decide) (by decide) (by decide) (by decide) r655
set_option maxRecDepth 4096 in
theorem r657 : lower p414 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r658 : lower p415 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp414 (by decide) (by decide) (by decide) (by decide) (by decide) r657
set_option maxRecDepth 4096 in
theorem r659 : lower p416 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r660 : lower p417 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r661 : lower p418 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp417 (by decide) (by decide) (by decide) (by decide) (by decide) r660
set_option maxRecDepth 4096 in
theorem s662 : lower p419 387389207 3 := by
  exact mapRule move7 closedp256 (by decide) (by decide) r377
set_option maxRecDepth 4096 in
theorem r663 : lower p420 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp419 (by decide) (by decide) (by decide) (by decide) (by decide) s662
set_option maxRecDepth 4096 in
theorem r665 : lower p422 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r666 : lower p423 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem s224 : lower p157 387389207 4 := by
  exact mapRule move17 closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r667 : lower p424 18284823 4 := by
  exact mapRule (pos 2 false) closedp157 (by decide) (by decide) s224
set_option maxRecDepth 4096 in
theorem r668 : lower p425 18284823 4 := by
  exact mapRule (pos 2 false) closedp157 (by decide) (by decide) s224
set_option maxRecDepth 4096 in
theorem r669 : lower p426 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r670 : lower p427 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r671 : lower p428 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r672 : lower p429 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r673 : lower p430 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp87 (by decide) (by decide) (by decide) (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem s71 : lower p53 18284823 4 := by
  exact mapRule move1 closedp36 (by decide) (by decide) r42
set_option maxRecDepth 4096 in
theorem s167 : lower p118 18284823 4 := by
  exact mapRule move1 closedp103 (by decide) (by decide) r135
set_option maxRecDepth 4096 in
theorem s254 : lower p175 18284823 4 := by
  exact mapRule move8 closedp156 (by decide) (by decide) r223
set_option maxRecDepth 4096 in
theorem s330 : lower p224 18284823 4 := by
  exact mapRule move1 closedp210 (by decide) (by decide) r301
set_option maxRecDepth 4096 in
theorem s410 : lower p274 18284823 4 := by
  exact mapRule move12 closedp141 (by decide) (by decide) r205
set_option maxRecDepth 4096 in
theorem s442 : lower p283 18284823 4 := by
  exact mapRule move6 closedp159 (by decide) (by decide) r226
set_option maxRecDepth 4096 in
theorem s473 : lower p292 18284823 4 := by
  exact mapRule move0 closedp201 (by decide) (by decide) r292
set_option maxRecDepth 4096 in
theorem s505 : lower p301 18284823 4 := by
  exact mapRule move6 closedp212 (by decide) (by decide) r303
set_option maxRecDepth 4096 in
theorem s534 : lower p310 18284823 4 := by
  exact mapRule move0 closedp248 (by decide) (by decide) r369
set_option maxRecDepth 4096 in
theorem s664 : lower p421 18284823 4 := by
  exact mapRule move1 closedp392 (by decide) (by decide) r635
set_option maxRecDepth 4096 in
theorem r674 : lower p431 18284823 5 := by
  apply branch [p27,p53,p88,p118,p402,p148,p175,p200,p224,p404,p246,p274,p283,p292,p301,p310,p324,p405,p355,p406,p384,p407,p409,p411,p413,p415,p416,p418,p420,p421,p422,p423,p424,p425,p426,p427,p428,p429,p430] (by decide) (by decide) (by decide)
  exact (consLower r31 (consLower s71 (consLower r120 (consLower s167 (consLower r645 (consLower s213 (consLower s254 (consLower r291 (consLower s330 (consLower r647 (consLower r367 (consLower s410 (consLower s442 (consLower s473 (consLower s505 (consLower s534 (consLower r567 (consLower r648 (consLower s598 (consLower r649 (consLower r627 (consLower r650 (consLower r652 (consLower r654 (consLower r656 (consLower r658 (consLower r659 (consLower r661 (consLower r663 (consLower s664 (consLower r665 (consLower r666 (consLower r667 (consLower r668 (consLower r669 (consLower r670 (consLower r671 (consLower r672 (consLower r673 (emptyLower 18284823 4))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r707 : lower p439 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r708 : lower p440 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp439 (by decide) (by decide) (by decide) (by decide) (by decide) r707
set_option maxRecDepth 4096 in
theorem r709 : lower p441 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r710 : lower p442 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp441 (by decide) (by decide) (by decide) (by decide) (by decide) r709
set_option maxRecDepth 4096 in
theorem r715 : lower p445 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r716 : lower p446 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r717 : lower p447 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r718 : lower p448 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r719 : lower p449 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp448 (by decide) (by decide) (by decide) (by decide) (by decide) r718
set_option maxRecDepth 4096 in
theorem s695 : lower p435 387389207 4 := by
  exact mapRule move9 closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r723 : lower p452 18284823 4 := by
  exact mapRule (pos 2 false) closedp435 (by decide) (by decide) s695
set_option maxRecDepth 4096 in
theorem r698 : lower p436 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r726 : lower p455 18284823 4 := by
  exact mapRule (pos 2 false) closedp436 (by decide) (by decide) r698
set_option maxRecDepth 4096 in
theorem r727 : lower p456 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r728 : lower p457 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r730 : lower p459 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r731 : lower p460 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp91 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem s73 : lower p54 18284823 4 := by
  exact mapRule move1 closedp38 (by decide) (by decide) r44
set_option maxRecDepth 4096 in
theorem s169 : lower p119 18284823 4 := by
  exact mapRule move1 closedp106 (by decide) (by decide) r139
set_option maxRecDepth 4096 in
theorem s257 : lower p176 18284823 4 := by
  exact mapRule move8 closedp160 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s332 : lower p225 18284823 4 := by
  exact mapRule move1 closedp214 (by decide) (by decide) r305
set_option maxRecDepth 4096 in
theorem s712 : lower p443 18284823 4 := by
  exact mapRule move0 closedp440 (by decide) (by decide) r708
set_option maxRecDepth 4096 in
theorem s414 : lower p275 18284823 4 := by
  exact mapRule move12 closedp143 (by decide) (by decide) r207
set_option maxRecDepth 4096 in
theorem s445 : lower p284 18284823 4 := by
  exact mapRule move13 closedp160 (by decide) (by decide) r227
set_option maxRecDepth 4096 in
theorem s476 : lower p293 18284823 4 := by
  exact mapRule move0 closedp203 (by decide) (by decide) r294
set_option maxRecDepth 4096 in
theorem s507 : lower p302 18284823 4 := by
  exact mapRule move6 closedp214 (by decide) (by decide) r305
set_option maxRecDepth 4096 in
theorem s714 : lower p444 18284823 4 := by
  exact mapRule move0 closedp442 (by decide) (by decide) r710
set_option maxRecDepth 4096 in
theorem s540 : lower p311 18284823 4 := by
  exact mapRule move0 closedp252 (by decide) (by decide) r373
set_option maxRecDepth 4096 in
theorem s685 : lower p432 18284823 4 := by
  exact mapRule move0 closedp415 (by decide) (by decide) r658
set_option maxRecDepth 4096 in
theorem s721 : lower p450 18284823 4 := by
  exact mapRule move0 closedp449 (by decide) (by decide) r719
set_option maxRecDepth 4096 in
theorem s722 : lower p451 18284823 4 := by
  exact mapRule move1 closedp395 (by decide) (by decide) r638
set_option maxRecDepth 4096 in
theorem s724 : lower p453 18284823 4 := by
  exact mapRule move1 closedp425 (by decide) (by decide) r668
set_option maxRecDepth 4096 in
theorem s725 : lower p454 18284823 4 := by
  exact mapRule move6 closedp425 (by decide) (by decide) r668
set_option maxRecDepth 4096 in
theorem s729 : lower p458 18284823 4 := by
  exact mapRule move0 closedp457 (by decide) (by decide) r728
set_option maxRecDepth 4096 in
theorem r732 : lower p461 18284823 5 := by
  apply branch [p30,p54,p92,p119,p440,p150,p176,p203,p225,p442,p252,p443,p275,p284,p293,p302,p444,p311,p326,p445,p357,p446,p386,p415,p432,p447,p449,p450,p451,p452,p453,p454,p455,p456,p457,p458,p459,p460] (by decide) (by decide) (by decide)
  exact (consLower r35 (consLower s73 (consLower r124 (consLower s169 (consLower r708 (consLower s217 (consLower s257 (consLower r294 (consLower s332 (consLower r710 (consLower r373 (consLower s712 (consLower s414 (consLower s445 (consLower s476 (consLower s507 (consLower s714 (consLower s540 (consLower r569 (consLower r715 (consLower s600 (consLower r716 (consLower r629 (consLower r658 (consLower s685 (consLower r717 (consLower r719 (consLower s721 (consLower s722 (consLower r723 (consLower s724 (consLower s725 (consLower r726 (consLower r727 (consLower r728 (consLower s729 (consLower r730 (consLower r731 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r733 : lower p462 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r734 : lower p463 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r737 : lower p466 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r738 : lower p467 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r739 : lower p468 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r741 : lower p470 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r746 : lower p475 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r747 : lower p476 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r749 : lower p478 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r750 : lower p479 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s76 : lower p55 18284823 4 := by
  exact mapRule move1 closedp41 (by decide) (by decide) r47
set_option maxRecDepth 4096 in
theorem s170 : lower p120 18284823 4 := by
  exact mapRule move1 closedp107 (by decide) (by decide) r140
set_option maxRecDepth 4096 in
theorem s258 : lower p177 18284823 4 := by
  exact mapRule move1 closedp162 (by decide) (by decide) r229
set_option maxRecDepth 4096 in
theorem s333 : lower p226 18284823 4 := by
  exact mapRule move1 closedp215 (by decide) (by decide) r306
set_option maxRecDepth 4096 in
theorem s415 : lower p276 18284823 4 := by
  exact mapRule move12 closedp144 (by decide) (by decide) r208
set_option maxRecDepth 4096 in
theorem s735 : lower p464 18284823 4 := by
  exact mapRule move0 closedp462 (by decide) (by decide) r733
set_option maxRecDepth 4096 in
theorem s446 : lower p285 18284823 4 := by
  exact mapRule move6 closedp162 (by decide) (by decide) r229
set_option maxRecDepth 4096 in
theorem s477 : lower p294 18284823 4 := by
  exact mapRule move0 closedp204 (by decide) (by decide) r295
set_option maxRecDepth 4096 in
theorem s736 : lower p465 18284823 4 := by
  exact mapRule move0 closedp463 (by decide) (by decide) r734
set_option maxRecDepth 4096 in
theorem s508 : lower p303 18284823 4 := by
  exact mapRule move6 closedp215 (by decide) (by decide) r306
set_option maxRecDepth 4096 in
theorem s541 : lower p312 18284823 4 := by
  exact mapRule move0 closedp253 (by decide) (by decide) r374
set_option maxRecDepth 4096 in
theorem s686 : lower p433 18284823 4 := by
  exact mapRule move0 closedp416 (by decide) (by decide) r659
set_option maxRecDepth 4096 in
theorem s740 : lower p469 18284823 4 := by
  exact mapRule move0 closedp468 (by decide) (by decide) r739
set_option maxRecDepth 4096 in
theorem s742 : lower p471 18284823 4 := by
  exact mapRule move1 closedp396 (by decide) (by decide) r639
set_option maxRecDepth 4096 in
theorem s743 : lower p472 18284823 4 := by
  exact mapRule move1 closedp426 (by decide) (by decide) r669
set_option maxRecDepth 4096 in
theorem s744 : lower p473 18284823 4 := by
  exact mapRule move6 closedp426 (by decide) (by decide) r669
set_option maxRecDepth 4096 in
theorem s745 : lower p474 18284823 4 := by
  exact mapRule move1 closedp456 (by decide) (by decide) r727
set_option maxRecDepth 4096 in
theorem s748 : lower p477 18284823 4 := by
  exact mapRule move0 closedp476 (by decide) (by decide) r747
set_option maxRecDepth 4096 in
theorem r751 : lower p480 18284823 5 := by
  apply branch [p31,p55,p96,p120,p151,p462,p177,p204,p463,p226,p253,p276,p464,p285,p294,p465,p303,p312,p327,p358,p466,p387,p467,p416,p433,p447,p468,p469,p470,p471,p472,p473,p474,p475,p476,p477,p478,p479] (by decide) (by decide) (by decide)
  exact (consLower r36 (consLower s76 (consLower r128 (consLower s170 (consLower s218 (consLower r733 (consLower s258 (consLower r295 (consLower r734 (consLower s333 (consLower r374 (consLower s415 (consLower s735 (consLower s446 (consLower s477 (consLower s736 (consLower s508 (consLower s541 (consLower r570 (consLower s601 (consLower r737 (consLower r630 (consLower r738 (consLower r659 (consLower s686 (consLower r717 (consLower r739 (consLower s740 (consLower r741 (consLower s742 (consLower s743 (consLower s744 (consLower s745 (consLower r746 (consLower r747 (consLower s748 (consLower r749 (consLower r750 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r752 : lower p481 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r171 : lower p121 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s753 : lower p482 387389207 3 := by
  exact mapRule move18 closedp121 (by decide) (by decide) r171
set_option maxRecDepth 4096 in
theorem r754 : lower p483 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp482 (by decide) (by decide) (by decide) (by decide) (by decide) s753
set_option maxRecDepth 4096 in
theorem r755 : lower p484 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r756 : lower p485 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem s757 : lower p486 387389207 3 := by
  exact mapRule move18 closedp448 (by decide) (by decide) r718
set_option maxRecDepth 4096 in
theorem r758 : lower p487 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp486 (by decide) (by decide) (by decide) (by decide) (by decide) s757
set_option maxRecDepth 4096 in
theorem r759 : lower p488 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r760 : lower p489 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp488 (by decide) (by decide) (by decide) (by decide) (by decide) r759
set_option maxRecDepth 4096 in
theorem s761 : lower p490 387389207 3 := by
  exact mapRule move19 closedp153 (by decide) (by decide) r220
set_option maxRecDepth 4096 in
theorem r762 : lower p491 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp490 (by decide) (by decide) (by decide) (by decide) (by decide) s761
set_option maxRecDepth 4096 in
theorem s763 : lower p492 387389207 3 := by
  exact mapRule move18 closedp32 (by decide) (by decide) r37
set_option maxRecDepth 4096 in
theorem r764 : lower p493 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp492 (by decide) (by decide) (by decide) (by decide) (by decide) s763
set_option maxRecDepth 4096 in
theorem r765 : lower p494 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r771 : lower p500 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r772 : lower p501 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r773 : lower p502 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem r774 : lower p503 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) r129
set_option maxRecDepth 4096 in
theorem s77 : lower p56 18284823 4 := by
  exact mapRule move1 closedp42 (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem s172 : lower p122 18284823 4 := by
  exact mapRule move1 closedp108 (by decide) (by decide) r141
set_option maxRecDepth 4096 in
theorem s260 : lower p178 18284823 4 := by
  exact mapRule move1 closedp164 (by decide) (by decide) r231
set_option maxRecDepth 4096 in
theorem s335 : lower p228 18284823 4 := by
  exact mapRule move1 closedp216 (by decide) (by decide) r307
set_option maxRecDepth 4096 in
theorem s417 : lower p277 18284823 4 := by
  exact mapRule move0 closedp154 (by decide) (by decide) r221
set_option maxRecDepth 4096 in
theorem s447 : lower p286 18284823 4 := by
  exact mapRule move6 closedp165 (by decide) (by decide) r232
set_option maxRecDepth 4096 in
theorem s478 : lower p295 18284823 4 := by
  exact mapRule move0 closedp207 (by decide) (by decide) r298
set_option maxRecDepth 4096 in
theorem s510 : lower p304 18284823 4 := by
  exact mapRule move6 closedp217 (by decide) (by decide) r308
set_option maxRecDepth 4096 in
theorem s543 : lower p313 18284823 4 := by
  exact mapRule move0 closedp259 (by decide) (by decide) r380
set_option maxRecDepth 4096 in
theorem s688 : lower p434 18284823 4 := by
  exact mapRule move0 closedp420 (by decide) (by decide) r663
set_option maxRecDepth 4096 in
theorem s766 : lower p495 18284823 4 := by
  exact mapRule move1 closedp397 (by decide) (by decide) r640
set_option maxRecDepth 4096 in
theorem s767 : lower p496 18284823 4 := by
  exact mapRule move1 closedp427 (by decide) (by decide) r670
set_option maxRecDepth 4096 in
theorem s768 : lower p497 18284823 4 := by
  exact mapRule move6 closedp428 (by decide) (by decide) r671
set_option maxRecDepth 4096 in
theorem s769 : lower p498 18284823 4 := by
  exact mapRule move1 closedp457 (by decide) (by decide) r728
set_option maxRecDepth 4096 in
theorem s770 : lower p499 18284823 4 := by
  exact mapRule move1 closedp476 (by decide) (by decide) r747
set_option maxRecDepth 4096 in
theorem r775 : lower p504 18284823 5 := by
  apply branch [p33,p56,p98,p122,p152,p178,p206,p228,p257,p277,p481,p286,p295,p483,p304,p313,p328,p359,p484,p388,p485,p418,p487,p434,p449,p468,p489,p491,p493,p494,p495,p496,p497,p498,p499,p500,p501,p502,p503] (by decide) (by decide) (by decide)
  exact (consLower r38 (consLower s77 (consLower r130 (consLower s172 (consLower s219 (consLower s260 (consLower r297 (consLower s335 (consLower r378 (consLower s417 (consLower r752 (consLower s447 (consLower s478 (consLower r754 (consLower s510 (consLower s543 (consLower r571 (consLower r602 (consLower r755 (consLower r631 (consLower r756 (consLower r661 (consLower r758 (consLower s688 (consLower r719 (consLower r739 (consLower r760 (consLower r762 (consLower r764 (consLower r765 (consLower s766 (consLower s767 (consLower s768 (consLower s769 (consLower s770 (consLower r771 (consLower r772 (consLower r773 (consLower r774 (emptyLower 18284823 4))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r900 : lower p521 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r901 : lower p522 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r902 : lower p523 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r903 : lower p524 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r906 : lower p527 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r908 : lower p529 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r909 : lower p530 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r910 : lower p531 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp59 (by decide) (by decide) (by decide) (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem s86 : lower p57 18284823 4 := by
  exact mapRule move1 closedp44 (by decide) (by decide) r50
set_option maxRecDepth 4096 in
theorem s185 : lower p123 18284823 4 := by
  exact mapRule move1 closedp110 (by decide) (by decide) r143
set_option maxRecDepth 4096 in
theorem s269 : lower p179 18284823 4 := by
  exact mapRule move8 closedp165 (by decide) (by decide) r232
set_option maxRecDepth 4096 in
theorem s347 : lower p229 18284823 4 := by
  exact mapRule move1 closedp218 (by decide) (by decide) r309
set_option maxRecDepth 4096 in
theorem s428 : lower p278 18284823 4 := by
  exact mapRule move12 closedp165 (by decide) (by decide) r232
set_option maxRecDepth 4096 in
theorem s457 : lower p287 18284823 4 := by
  exact mapRule move13 closedp165 (by decide) (by decide) r232
set_option maxRecDepth 4096 in
theorem s904 : lower p525 18284823 4 := by
  exact mapRule move0 closedp523 (by decide) (by decide) r902
set_option maxRecDepth 4096 in
theorem s905 : lower p526 18284823 4 := by
  exact mapRule move0 closedp524 (by decide) (by decide) r903
set_option maxRecDepth 4096 in
theorem s491 : lower p296 18284823 4 := by
  exact mapRule move0 closedp218 (by decide) (by decide) r309
set_option maxRecDepth 4096 in
theorem s522 : lower p305 18284823 4 := by
  exact mapRule move6 closedp218 (by decide) (by decide) r309
set_option maxRecDepth 4096 in
theorem s557 : lower p314 18284823 4 := by
  exact mapRule move0 closedp269 (by decide) (by decide) r390
set_option maxRecDepth 4096 in
theorem s705 : lower p437 18284823 4 := by
  exact mapRule move0 closedp430 (by decide) (by decide) r673
set_option maxRecDepth 4096 in
theorem s795 : lower p505 18284823 4 := by
  exact mapRule move0 closedp502 (by decide) (by decide) r773
set_option maxRecDepth 4096 in
theorem s818 : lower p507 18284823 4 := by
  exact mapRule move1 closedp399 (by decide) (by decide) r642
set_option maxRecDepth 4096 in
theorem s834 : lower p509 18284823 4 := by
  exact mapRule move1 closedp430 (by decide) (by decide) r673
set_option maxRecDepth 4096 in
theorem s850 : lower p511 18284823 4 := by
  exact mapRule move6 closedp430 (by decide) (by decide) r673
set_option maxRecDepth 4096 in
theorem s863 : lower p513 18284823 4 := by
  exact mapRule move1 closedp460 (by decide) (by decide) r731
set_option maxRecDepth 4096 in
theorem s874 : lower p515 18284823 4 := by
  exact mapRule move1 closedp478 (by decide) (by decide) r749
set_option maxRecDepth 4096 in
theorem s886 : lower p517 18284823 4 := by
  exact mapRule move1 closedp502 (by decide) (by decide) r773
set_option maxRecDepth 4096 in
theorem s897 : lower p519 18284823 4 := by
  exact mapRule move6 closedp502 (by decide) (by decide) r773
set_option maxRecDepth 4096 in
theorem s907 : lower p528 18284823 4 := by
  exact mapRule move0 closedp527 (by decide) (by decide) r906
set_option maxRecDepth 4096 in
theorem s911 : lower p532 18284823 4 := by
  exact mapRule move0 closedp531 (by decide) (by decide) r910
set_option maxRecDepth 4096 in
theorem r912 : lower p533 18284823 5 := by
  apply branch [p44,p57,p521,p522,p110,p123,p166,p179,p523,p524,p218,p229,p269,p278,p287,p525,p526,p296,p305,p314,p340,p368,p399,p430,p437,p460,p478,p502,p505,p507,p509,p511,p513,p515,p517,p519,p527,p528,p529,p530,p531,p532] (by decide) (by decide) (by decide)
  exact (consLower r50 (consLower s86 (consLower r900 (consLower r901 (consLower r143 (consLower s185 (consLower s233 (consLower s269 (consLower r902 (consLower r903 (consLower r309 (consLower s347 (consLower r390 (consLower s428 (consLower s457 (consLower s904 (consLower s905 (consLower s491 (consLower s522 (consLower s557 (consLower r583 (consLower s611 (consLower r642 (consLower r673 (consLower s705 (consLower r731 (consLower r749 (consLower r773 (consLower s795 (consLower s818 (consLower s834 (consLower s850 (consLower s863 (consLower s874 (consLower s886 (consLower s897 (consLower r906 (consLower s907 (consLower r908 (consLower r909 (consLower r910 (consLower s911 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem s87 : lower p58 18284823 5 := by
  exact mapRule move1 closedp45 (by decide) (by decide) r51
set_option maxRecDepth 4096 in
theorem s186 : lower p124 18284823 5 := by
  exact mapRule move1 closedp111 (by decide) (by decide) r144
set_option maxRecDepth 4096 in
theorem s270 : lower p180 18284823 5 := by
  exact mapRule move1 closedp167 (by decide) (by decide) r234
set_option maxRecDepth 4096 in
theorem s348 : lower p230 18284823 5 := by
  exact mapRule move1 closedp219 (by decide) (by decide) r310
set_option maxRecDepth 4096 in
theorem s429 : lower p279 18284823 5 := by
  exact mapRule move0 closedp167 (by decide) (by decide) r234
set_option maxRecDepth 4096 in
theorem s458 : lower p288 18284823 5 := by
  exact mapRule move6 closedp167 (by decide) (by decide) r234
set_option maxRecDepth 4096 in
theorem s492 : lower p297 18284823 5 := by
  exact mapRule move0 closedp219 (by decide) (by decide) r310
set_option maxRecDepth 4096 in
theorem s523 : lower p306 18284823 5 := by
  exact mapRule move6 closedp219 (by decide) (by decide) r310
set_option maxRecDepth 4096 in
theorem s558 : lower p315 18284823 5 := by
  exact mapRule move0 closedp270 (by decide) (by decide) r391
set_option maxRecDepth 4096 in
theorem s706 : lower p438 18284823 5 := by
  exact mapRule move0 closedp431 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s797 : lower p506 18284823 5 := by
  exact mapRule move0 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s819 : lower p508 18284823 5 := by
  exact mapRule move1 closedp400 (by decide) (by decide) r643
set_option maxRecDepth 4096 in
theorem s835 : lower p510 18284823 5 := by
  exact mapRule move1 closedp431 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s851 : lower p512 18284823 5 := by
  exact mapRule move6 closedp431 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s864 : lower p514 18284823 5 := by
  exact mapRule move1 closedp461 (by decide) (by decide) r732
set_option maxRecDepth 4096 in
theorem s876 : lower p516 18284823 5 := by
  exact mapRule move1 closedp480 (by decide) (by decide) r751
set_option maxRecDepth 4096 in
theorem s888 : lower p518 18284823 5 := by
  exact mapRule move1 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s899 : lower p520 18284823 5 := by
  exact mapRule move6 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem r913 : lower p534 18284823 6 := by
  apply branch [p45,p58,p111,p124,p167,p180,p219,p230,p270,p279,p288,p297,p306,p315,p341,p369,p400,p431,p438,p461,p480,p504,p506,p508,p510,p512,p514,p516,p518,p520,p533] (by decide) (by decide) (by decide)
  exact (consLower r51 (consLower s87 (consLower r144 (consLower s186 (consLower r234 (consLower s270 (consLower r310 (consLower s348 (consLower r391 (consLower s429 (consLower s458 (consLower s492 (consLower s523 (consLower s558 (consLower r584 (consLower r612 (consLower r643 (consLower r674 (consLower s706 (consLower r732 (consLower r751 (consLower r775 (consLower s797 (consLower s819 (consLower s835 (consLower s851 (consLower s864 (consLower s876 (consLower s888 (consLower s899 (consLower r912 (emptyLower 18284823 5))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r2457 : lower p549 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r2459 : lower p551 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r2461 : lower p553 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp83 (by decide) (by decide) (by decide) (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r2553 : lower p557 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r2554 : lower p558 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp172 (by decide) (by decide) (by decide) (by decide) (by decide) s251
set_option maxRecDepth 4096 in
theorem r2555 : lower p559 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp174 (by decide) (by decide) (by decide) (by decide) (by decide) s253
set_option maxRecDepth 4096 in
theorem r2556 : lower p560 18284823 5 := by
  exact oneRule (i:=1) (b:=false) closedp93 (by decide) (by decide) (by decide) (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem s1022 : lower p535 387389207 4 := by
  exact mapRule move19 closedp93 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r2557 : lower p561 18284823 5 := by
  exact oneRule (i:=1) (b:=false) closedp535 (by decide) (by decide) (by decide) (by decide) (by decide) s1022
set_option maxRecDepth 4096 in
theorem r2558 : lower p562 18284823 5 := by
  exact oneRule (i:=2) (b:=false) closedp83 (by decide) (by decide) (by decide) (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r2600 : lower p570 18284823 5 := by
  exact oneRule (i:=1) (b:=false) closedp83 (by decide) (by decide) (by decide) (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem s1040 : lower p536 387389207 4 := by
  exact mapRule move5 closedp390 (by decide) (by decide) r633
set_option maxRecDepth 4096 in
theorem r2603 : lower p573 18284823 5 := by
  exact oneRule (i:=1) (b:=false) closedp536 (by decide) (by decide) (by decide) (by decide) (by decide) s1040
set_option maxRecDepth 4096 in
theorem r2604 : lower p574 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r2605 : lower p575 18284823 5 := by
  exact oneRule (i:=0) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem s2458 : lower p550 18284823 5 := by
  exact mapRule move4 closedp549 (by decide) (by decide) r2457
set_option maxRecDepth 4096 in
theorem s1161 : lower p537 18284823 5 := by
  exact mapRule move4 closedp219 (by decide) (by decide) r310
set_option maxRecDepth 4096 in
theorem s1936 : lower p543 18284823 5 := by
  exact mapRule move8 closedp270 (by decide) (by decide) r391
set_option maxRecDepth 4096 in
theorem s2460 : lower p552 18284823 5 := by
  exact mapRule move4 closedp551 (by decide) (by decide) r2459
set_option maxRecDepth 4096 in
theorem s2462 : lower p554 18284823 5 := by
  exact mapRule move4 closedp553 (by decide) (by decide) r2461
set_option maxRecDepth 4096 in
theorem s2514 : lower p555 18284823 5 := by
  exact mapRule move12 closedp400 (by decide) (by decide) r643
set_option maxRecDepth 4096 in
theorem s2552 : lower p556 18284823 5 := by
  exact mapRule move13 closedp431 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s2593 : lower p563 18284823 5 := by
  exact mapRule move10 closedp431 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s2594 : lower p564 18284823 5 := by
  exact mapRule move4 closedp557 (by decide) (by decide) r2553
set_option maxRecDepth 4096 in
theorem s2595 : lower p565 18284823 5 := by
  exact mapRule move4 closedp558 (by decide) (by decide) r2554
set_option maxRecDepth 4096 in
theorem s2596 : lower p566 18284823 5 := by
  exact mapRule move4 closedp559 (by decide) (by decide) r2555
set_option maxRecDepth 4096 in
theorem s2597 : lower p567 18284823 5 := by
  exact mapRule move4 closedp560 (by decide) (by decide) r2556
set_option maxRecDepth 4096 in
theorem s2598 : lower p568 18284823 5 := by
  exact mapRule move4 closedp561 (by decide) (by decide) r2557
set_option maxRecDepth 4096 in
theorem s2599 : lower p569 18284823 5 := by
  exact mapRule move4 closedp562 (by decide) (by decide) r2558
set_option maxRecDepth 4096 in
theorem s2601 : lower p571 18284823 5 := by
  exact mapRule move20 closedp559 (by decide) (by decide) r2555
set_option maxRecDepth 4096 in
theorem s2602 : lower p572 18284823 5 := by
  exact mapRule move21 closedp559 (by decide) (by decide) r2555
set_option maxRecDepth 4096 in
theorem s2606 : lower p576 18284823 5 := by
  exact mapRule move4 closedp575 (by decide) (by decide) r2605
set_option maxRecDepth 4096 in
theorem r2607 : lower p577 18284823 6 := by
  apply branch [p549,p219,p550,p537,p543,p551,p552,p553,p554,p555,p556,p557,p558,p559,p560,p561,p562,p563,p564,p565,p566,p567,p568,p569,p570,p571,p572,p573,p574,p575,p576] (by decide) (by decide) (by decide)
  exact (consLower r2457 (consLower r310 (consLower s2458 (consLower s1161 (consLower s1936 (consLower r2459 (consLower s2460 (consLower r2461 (consLower s2462 (consLower s2514 (consLower s2552 (consLower r2553 (consLower r2554 (consLower r2555 (consLower r2556 (consLower r2557 (consLower r2558 (consLower s2593 (consLower s2594 (consLower s2595 (consLower s2596 (consLower s2597 (consLower s2598 (consLower s2599 (consLower r2600 (consLower s2601 (consLower s2602 (consLower r2603 (consLower r2604 (consLower r2605 (consLower s2606 (emptyLower 18284823 5))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r4158 : lower p598 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4159 : lower p598 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4160 : lower p599 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p598 else p598) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp598
    · exact closedp598
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4158
    · exact r4159
set_option maxRecDepth 4096 in
theorem r4161 : lower p600 18284823 4 := by
  exact mapRule (pos 2 false) closedp83 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem r4162 : lower p601 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4163 : lower p601 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4164 : lower p602 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p601 else p601) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp601
    · exact closedp601
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4162
    · exact r4163
set_option maxRecDepth 4096 in
theorem r4165 : lower p603 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4166 : lower p603 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4167 : lower p604 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p603 else p603) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp603
    · exact closedp603
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4165
    · exact r4166
set_option maxRecDepth 4096 in
theorem r4168 : lower p605 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4169 : lower p606 18284823 4 := by
  exact mapRule (pos 2 false) closedp172 (by decide) (by decide) s251
set_option maxRecDepth 4096 in
theorem r4173 : lower p608 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4174 : lower p608 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4175 : lower p609 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p608 else p608) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp608
    · exact closedp608
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4173
    · exact r4174
set_option maxRecDepth 4096 in
theorem r4176 : lower p610 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4178 : lower p612 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4182 : lower p614 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4183 : lower p614 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4184 : lower p615 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p614 else p614) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp614
    · exact closedp614
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4182
    · exact r4183
set_option maxRecDepth 4096 in
theorem r4192 : lower p619 18284823 4 := by
  exact mapRule (pos 2 false) closedp172 (by decide) (by decide) s251
set_option maxRecDepth 4096 in
theorem r4193 : lower p620 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4194 : lower p620 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4195 : lower p621 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p620 else p620) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp620
    · exact closedp620
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4193
    · exact r4194
set_option maxRecDepth 4096 in
theorem r4196 : lower p622 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4197 : lower p622 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4198 : lower p623 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p622 else p622) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp622
    · exact closedp622
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4196
    · exact r4197
set_option maxRecDepth 4096 in
theorem r4202 : lower p625 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4203 : lower p625 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4204 : lower p626 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p625 else p625) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp625
    · exact closedp625
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4202
    · exact r4203
set_option maxRecDepth 4096 in
theorem r4208 : lower p628 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4209 : lower p628 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4210 : lower p629 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p628 else p628) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp628
    · exact closedp628
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4208
    · exact r4209
set_option maxRecDepth 4096 in
theorem r4211 : lower p630 18284823 4 := by
  exact mapRule (pos 2 false) closedp155 (by decide) (by decide) s222
set_option maxRecDepth 4096 in
theorem r4212 : lower p631 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4213 : lower p632 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4214 : lower p633 18284823 4 := by
  exact mapRule (pos 2 false) closedp155 (by decide) (by decide) s222
set_option maxRecDepth 4096 in
theorem r4216 : lower p635 18284823 4 := by
  exact mapRule (pos 3 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4217 : lower p636 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4219 : lower p638 18284823 4 := by
  exact mapRule (pos 2 false) closedp129 (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4220 : lower p639 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s1484 : lower p538 18284823 4 := by
  exact mapRule move4 closedp481 (by decide) (by decide) r752
set_option maxRecDepth 4096 in
theorem s2201 : lower p544 18284823 4 := by
  exact mapRule move8 closedp484 (by decide) (by decide) r755
set_option maxRecDepth 4096 in
theorem s4172 : lower p607 18284823 4 := by
  exact mapRule move0 closedp599 (by decide) (by decide) r4160
set_option maxRecDepth 4096 in
theorem s3218 : lower p582 18284823 4 := by
  exact mapRule move12 closedp481 (by decide) (by decide) r752
set_option maxRecDepth 4096 in
theorem s3740 : lower p587 18284823 4 := by
  exact mapRule move13 closedp484 (by decide) (by decide) r755
set_option maxRecDepth 4096 in
theorem s4177 : lower p611 18284823 4 := by
  exact mapRule move0 closedp600 (by decide) (by decide) r4161
set_option maxRecDepth 4096 in
theorem s4181 : lower p613 18284823 4 := by
  exact mapRule move0 closedp602 (by decide) (by decide) r4164
set_option maxRecDepth 4096 in
theorem s4187 : lower p616 18284823 4 := by
  exact mapRule move0 closedp604 (by decide) (by decide) r4167
set_option maxRecDepth 4096 in
theorem s4190 : lower p617 18284823 4 := by
  exact mapRule move0 closedp609 (by decide) (by decide) r4175
set_option maxRecDepth 4096 in
theorem s4191 : lower p618 18284823 4 := by
  exact mapRule move10 closedp523 (by decide) (by decide) r902
set_option maxRecDepth 4096 in
theorem s4201 : lower p624 18284823 4 := by
  exact mapRule move0 closedp623 (by decide) (by decide) r4198
set_option maxRecDepth 4096 in
theorem s4207 : lower p627 18284823 4 := by
  exact mapRule move0 closedp626 (by decide) (by decide) r4204
set_option maxRecDepth 4096 in
theorem s4215 : lower p634 18284823 4 := by
  exact mapRule move0 closedp632 (by decide) (by decide) r4213
set_option maxRecDepth 4096 in
theorem s4218 : lower p637 18284823 4 := by
  exact mapRule move0 closedp635 (by decide) (by decide) r4216
set_option maxRecDepth 4096 in
theorem r4221 : lower p640 18284823 5 := by
  apply branch [p316,p599,p538,p544,p600,p602,p604,p605,p606,p607,p582,p609,p587,p610,p611,p612,p613,p615,p616,p617,p618,p619,p621,p623,p624,p626,p627,p629,p630,p631,p632,p633,p634,p635,p636,p637,p638,p639] (by decide) (by decide) (by decide)
  exact (consLower r559 (consLower r4160 (consLower s1484 (consLower s2201 (consLower r4161 (consLower r4164 (consLower r4167 (consLower r4168 (consLower r4169 (consLower s4172 (consLower s3218 (consLower r4175 (consLower s3740 (consLower r4176 (consLower s4177 (consLower r4178 (consLower s4181 (consLower r4184 (consLower s4187 (consLower s4190 (consLower s4191 (consLower r4192 (consLower r4195 (consLower r4198 (consLower s4201 (consLower r4204 (consLower s4207 (consLower r4210 (consLower r4211 (consLower r4212 (consLower r4213 (consLower r4214 (consLower s4215 (consLower r4216 (consLower r4217 (consLower s4218 (consLower r4219 (consLower r4220 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r4310 : lower p687 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4311 : lower p687 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4312 : lower p688 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p687 else p687) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp687
    · exact closedp687
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4310
    · exact r4311
set_option maxRecDepth 4096 in
theorem r4313 : lower p689 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4314 : lower p689 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4315 : lower p690 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p689 else p689) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp689
    · exact closedp689
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4313
    · exact r4314
set_option maxRecDepth 4096 in
theorem s4258 : lower p647 387389207 3 := by
  exact mapRule move22 closedp87 (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r4259 : lower p648 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp647 (by decide) (by decide) (by decide) (by decide) (by decide) s4258
set_option maxRecDepth 4096 in
theorem r4316 : lower p691 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4317 : lower p691 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4318 : lower p692 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p691 else p691) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp691
    · exact closedp691
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4316
    · exact r4317
set_option maxRecDepth 4096 in
theorem s4255 : lower p644 387389207 3 := by
  exact mapRule move22 closedp59 (by decide) (by decide) r88
set_option maxRecDepth 4096 in
theorem r4262 : lower p651 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem r4263 : lower p652 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem r4266 : lower p655 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4267 : lower p655 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4268 : lower p656 18284823 4 := by
  apply twoRule (i:=1) (q:=fun b => if b then p655 else p655) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp655
    · exact closedp655
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4266
    · exact r4267
set_option maxRecDepth 4096 in
theorem s4271 : lower p658 387389207 3 := by
  exact mapRule move22 closedp91 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r4272 : lower p659 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp658 (by decide) (by decide) (by decide) (by decide) (by decide) s4271
set_option maxRecDepth 4096 in
theorem r4279 : lower p663 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem s4280 : lower p664 387389207 3 := by
  exact mapRule move22 closedp62 (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem r4281 : lower p665 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp664 (by decide) (by decide) (by decide) (by decide) (by decide) s4280
set_option maxRecDepth 4096 in
theorem s4282 : lower p666 387389207 3 := by
  exact mapRule move22 closedp69 (by decide) (by decide) r98
set_option maxRecDepth 4096 in
theorem r4283 : lower p667 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp666 (by decide) (by decide) (by decide) (by decide) (by decide) s4282
set_option maxRecDepth 4096 in
theorem r4284 : lower p668 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s4287 : lower p670 387389207 3 := by
  exact mapRule move18 closedp64 (by decide) (by decide) r93
set_option maxRecDepth 4096 in
theorem r4288 : lower p671 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp670 (by decide) (by decide) (by decide) (by decide) (by decide) s4287
set_option maxRecDepth 4096 in
theorem r4289 : lower p672 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp658 (by decide) (by decide) (by decide) (by decide) (by decide) s4271
set_option maxRecDepth 4096 in
theorem s4292 : lower p674 387389207 3 := by
  exact mapRule move22 closedp1 (by decide) (by decide) r1
set_option maxRecDepth 4096 in
theorem r4293 : lower p675 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp674 (by decide) (by decide) (by decide) (by decide) (by decide) s4292
set_option maxRecDepth 4096 in
theorem r4294 : lower p676 18284823 4 := by
  exact oneRule (i:=1) (b:=false) closedp658 (by decide) (by decide) (by decide) (by decide) (by decide) s4271
set_option maxRecDepth 4096 in
theorem r4295 : lower p677 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4296 : lower p677 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4297 : lower p678 18284823 4 := by
  apply twoRule (i:=1) (q:=fun b => if b then p677 else p677) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp677
    · exact closedp677
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4295
    · exact r4296
set_option maxRecDepth 4096 in
theorem r4298 : lower p679 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4299 : lower p679 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4300 : lower p680 18284823 4 := by
  apply twoRule (i:=1) (q:=fun b => if b then p679 else p679) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp679
    · exact closedp679
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4298
    · exact r4299
set_option maxRecDepth 4096 in
theorem r4338 : lower p693 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4339 : lower p693 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4340 : lower p694 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p693 else p693) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp693
    · exact closedp693
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4338
    · exact r4339
set_option maxRecDepth 4096 in
theorem r4344 : lower p695 387389207 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4345 : lower p695 16843009 2 := by
  exact terminal oneOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4346 : lower p696 18284823 4 := by
  apply twoRule (i:=0) (q:=fun b => if b then p695 else p695) (u:=fun b => if b then 16843009 else 387389207)
  · intro b; cases b
    · exact closedp695
    · exact closedp695
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r4344
    · exact r4345
set_option maxRecDepth 4096 in
theorem r4307 : lower p685 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem s1486 : lower p539 18284823 4 := by
  exact mapRule move4 closedp485 (by decide) (by decide) r756
set_option maxRecDepth 4096 in
theorem s2203 : lower p545 18284823 4 := by
  exact mapRule move8 closedp487 (by decide) (by decide) r758
set_option maxRecDepth 4096 in
theorem s4256 : lower p645 18284823 4 := by
  exact mapRule move1 closedp688 (by decide) (by decide) r4312
set_option maxRecDepth 4096 in
theorem s4257 : lower p646 18284823 4 := by
  exact mapRule move1 closedp690 (by decide) (by decide) r4315
set_option maxRecDepth 4096 in
theorem s4261 : lower p650 18284823 4 := by
  exact mapRule move1 closedp692 (by decide) (by decide) r4318
set_option maxRecDepth 4096 in
theorem s3220 : lower p583 18284823 4 := by
  exact mapRule move12 closedp485 (by decide) (by decide) r756
set_option maxRecDepth 4096 in
theorem s3742 : lower p588 18284823 4 := by
  exact mapRule move13 closedp487 (by decide) (by decide) r758
set_option maxRecDepth 4096 in
theorem s4231 : lower p641 18284823 4 := by
  exact mapRule move1 closedp615 (by decide) (by decide) r4184
set_option maxRecDepth 4096 in
theorem s4264 : lower p653 18284823 4 := by
  exact mapRule move6 closedp688 (by decide) (by decide) r4312
set_option maxRecDepth 4096 in
theorem s4265 : lower p654 18284823 4 := by
  exact mapRule move6 closedp690 (by decide) (by decide) r4315
set_option maxRecDepth 4096 in
theorem s4270 : lower p657 18284823 4 := by
  exact mapRule move0 closedp648 (by decide) (by decide) r4259
set_option maxRecDepth 4096 in
theorem s4274 : lower p660 18284823 4 := by
  exact mapRule move6 closedp692 (by decide) (by decide) r4318
set_option maxRecDepth 4096 in
theorem s4277 : lower p661 18284823 4 := by
  exact mapRule move0 closedp656 (by decide) (by decide) r4268
set_option maxRecDepth 4096 in
theorem s4278 : lower p662 18284823 4 := by
  exact mapRule move10 closedp527 (by decide) (by decide) r906
set_option maxRecDepth 4096 in
theorem s4286 : lower p669 18284823 4 := by
  exact mapRule move0 closedp667 (by decide) (by decide) r4283
set_option maxRecDepth 4096 in
theorem s4291 : lower p673 18284823 4 := by
  exact mapRule move0 closedp671 (by decide) (by decide) r4288
set_option maxRecDepth 4096 in
theorem s4303 : lower p681 18284823 4 := by
  exact mapRule move0 closedp680 (by decide) (by decide) r4300
set_option maxRecDepth 4096 in
theorem s4304 : lower p682 18284823 4 := by
  exact mapRule move1 closedp694 (by decide) (by decide) r4340
set_option maxRecDepth 4096 in
theorem s4305 : lower p683 18284823 4 := by
  exact mapRule move6 closedp694 (by decide) (by decide) r4340
set_option maxRecDepth 4096 in
theorem s4306 : lower p684 18284823 4 := by
  exact mapRule move1 closedp696 (by decide) (by decide) r4346
set_option maxRecDepth 4096 in
theorem r4308 : lower p686 18284823 5 := by
  apply branch [p318,p539,p545,p645,p646,p648,p650,p651,p583,p612,p588,p641,p652,p653,p654,p656,p657,p659,p660,p661,p662,p663,p665,p667,p668,p669,p671,p672,p673,p675,p676,p678,p680,p681,p682,p683,p684,p685] (by decide) (by decide) (by decide)
  exact (consLower r561 (consLower s1486 (consLower s2203 (consLower s4256 (consLower s4257 (consLower r4259 (consLower s4261 (consLower r4262 (consLower s3220 (consLower r4178 (consLower s3742 (consLower s4231 (consLower r4263 (consLower s4264 (consLower s4265 (consLower r4268 (consLower s4270 (consLower r4272 (consLower s4274 (consLower s4277 (consLower s4278 (consLower r4279 (consLower r4281 (consLower r4283 (consLower r4284 (consLower s4286 (consLower r4288 (consLower r4289 (consLower s4291 (consLower r4293 (consLower r4294 (consLower r4297 (consLower r4300 (consLower s4303 (consLower s4304 (consLower s4305 (consLower s4306 (consLower r4307 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r4387 : lower p702 18284823 5 := by
  exact oneRule (i:=2) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4390 : lower p705 18284823 5 := by
  exact oneRule (i:=3) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4392 : lower p707 18284823 5 := by
  exact oneRule (i:=2) (b:=false) closedp129 (by decide) (by decide) (by decide) (by decide) (by decide) r192
set_option maxRecDepth 4096 in
theorem r4401 : lower p716 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem r4402 : lower p717 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem s4260 : lower p649 387389207 3 := by
  exact mapRule move22 closedp71 (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem r4404 : lower p719 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp649 (by decide) (by decide) (by decide) (by decide) (by decide) s4260
set_option maxRecDepth 4096 in
theorem r4406 : lower p721 18284823 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4408 : lower p723 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem r4416 : lower p731 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp670 (by decide) (by decide) (by decide) (by decide) (by decide) s4287
set_option maxRecDepth 4096 in
theorem r4418 : lower p733 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp674 (by decide) (by decide) (by decide) (by decide) (by decide) s4292
set_option maxRecDepth 4096 in
theorem r4433 : lower p746 18284823 4 := by
  exact oneRule (i:=0) (b:=false) closedp644 (by decide) (by decide) (by decide) (by decide) (by decide) s4255
set_option maxRecDepth 4096 in
theorem s1513 : lower p540 18284823 4 := by
  exact mapRule move4 closedp501 (by decide) (by decide) r772
set_option maxRecDepth 4096 in
theorem s2223 : lower p546 18284823 4 := by
  exact mapRule move8 closedp501 (by decide) (by decide) r772
set_option maxRecDepth 4096 in
theorem s4400 : lower p715 18284823 4 := by
  exact mapRule move10 closedp639 (by decide) (by decide) r4220
set_option maxRecDepth 4096 in
theorem s4403 : lower p718 18284823 4 := by
  exact mapRule move1 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s3247 : lower p584 18284823 4 := by
  exact mapRule move12 closedp501 (by decide) (by decide) r772
set_option maxRecDepth 4096 in
theorem s3762 : lower p589 18284823 4 := by
  exact mapRule move13 closedp501 (by decide) (by decide) r772
set_option maxRecDepth 4096 in
theorem s4253 : lower p642 18284823 4 := by
  exact mapRule move1 closedp639 (by decide) (by decide) r4220
set_option maxRecDepth 4096 in
theorem s4405 : lower p720 18284823 4 := by
  exact mapRule move11 closedp639 (by decide) (by decide) r4220
set_option maxRecDepth 4096 in
theorem s4407 : lower p722 18284823 4 := by
  exact mapRule move0 closedp716 (by decide) (by decide) r4401
set_option maxRecDepth 4096 in
theorem s4409 : lower p724 18284823 4 := by
  exact mapRule move0 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4410 : lower p725 18284823 4 := by
  exact mapRule move6 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4356 : lower p697 18284823 4 := by
  exact mapRule move1 closedp685 (by decide) (by decide) r4307
set_option maxRecDepth 4096 in
theorem s4411 : lower p726 18284823 4 := by
  exact mapRule move0 closedp719 (by decide) (by decide) r4404
set_option maxRecDepth 4096 in
theorem s4384 : lower p699 18284823 4 := by
  exact mapRule move10 closedp340 (by decide) (by decide) r583
set_option maxRecDepth 4096 in
theorem s4412 : lower p727 18284823 4 := by
  exact mapRule move10 closedp719 (by decide) (by decide) r4404
set_option maxRecDepth 4096 in
theorem s4413 : lower p728 18284823 4 := by
  exact mapRule move10 closedp716 (by decide) (by decide) r4401
set_option maxRecDepth 4096 in
theorem s4414 : lower p729 18284823 4 := by
  exact mapRule move10 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4415 : lower p730 18284823 4 := by
  exact mapRule move11 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4417 : lower p732 18284823 4 := by
  exact mapRule move0 closedp731 (by decide) (by decide) r4416
set_option maxRecDepth 4096 in
theorem s4419 : lower p734 18284823 4 := by
  exact mapRule move14 closedp719 (by decide) (by decide) r4404
set_option maxRecDepth 4096 in
theorem s4420 : lower p735 18284823 4 := by
  exact mapRule move14 closedp716 (by decide) (by decide) r4401
set_option maxRecDepth 4096 in
theorem s4421 : lower p736 18284823 4 := by
  exact mapRule move14 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4422 : lower p737 18284823 4 := by
  exact mapRule move15 closedp717 (by decide) (by decide) r4402
set_option maxRecDepth 4096 in
theorem s4423 : lower p738 18284823 4 := by
  exact mapRule move1 closedp731 (by decide) (by decide) r4416
set_option maxRecDepth 4096 in
theorem s4424 : lower p739 18284823 4 := by
  exact mapRule move6 closedp731 (by decide) (by decide) r4416
set_option maxRecDepth 4096 in
theorem s4425 : lower p740 18284823 4 := by
  exact mapRule move1 closedp733 (by decide) (by decide) r4418
set_option maxRecDepth 4096 in
theorem s4427 : lower p741 18284823 4 := by
  exact mapRule move10 closedp723 (by decide) (by decide) r4408
set_option maxRecDepth 4096 in
theorem s4428 : lower p742 18284823 4 := by
  exact mapRule move10 closedp685 (by decide) (by decide) r4307
set_option maxRecDepth 4096 in
theorem s4430 : lower p743 18284823 4 := by
  exact mapRule move11 closedp685 (by decide) (by decide) r4307
set_option maxRecDepth 4096 in
theorem s4431 : lower p744 18284823 4 := by
  exact mapRule move10 closedp733 (by decide) (by decide) r4418
set_option maxRecDepth 4096 in
theorem s4432 : lower p745 18284823 4 := by
  exact mapRule move11 closedp733 (by decide) (by decide) r4418
set_option maxRecDepth 4096 in
theorem r4434 : lower p747 18284823 5 := by
  apply branch [p340,p540,p546,p715,p716,p717,p718,p719,p584,p639,p589,p642,p720,p721,p722,p723,p724,p685,p725,p697,p726,p699,p727,p728,p729,p730,p731,p732,p733,p734,p735,p736,p737,p738,p739,p740,p741,p742,p743,p744,p745,p746] (by decide) (by decide) (by decide)
  exact (consLower r583 (consLower s1513 (consLower s2223 (consLower s4400 (consLower r4401 (consLower r4402 (consLower s4403 (consLower r4404 (consLower s3247 (consLower r4220 (consLower s3762 (consLower s4253 (consLower s4405 (consLower r4406 (consLower s4407 (consLower r4408 (consLower s4409 (consLower r4307 (consLower s4410 (consLower s4356 (consLower s4411 (consLower s4384 (consLower s4412 (consLower s4413 (consLower s4414 (consLower s4415 (consLower r4416 (consLower s4417 (consLower r4418 (consLower s4419 (consLower s4420 (consLower s4421 (consLower s4422 (consLower s4423 (consLower s4424 (consLower s4425 (consLower s4427 (consLower s4428 (consLower s4430 (consLower s4431 (consLower s4432 (consLower r4433 (emptyLower 18284823 4)))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem s1514 : lower p541 18284823 5 := by
  exact mapRule move4 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s2224 : lower p547 18284823 5 := by
  exact mapRule move8 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s2704 : lower p578 18284823 5 := by
  exact mapRule move1 closedp562 (by decide) (by decide) r2558
set_option maxRecDepth 4096 in
theorem s2842 : lower p580 18284823 5 := by
  exact mapRule move3 closedp574 (by decide) (by decide) r2604
set_option maxRecDepth 4096 in
theorem s3248 : lower p585 18284823 5 := by
  exact mapRule move12 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s3763 : lower p590 18284823 5 := by
  exact mapRule move13 closedp504 (by decide) (by decide) r775
set_option maxRecDepth 4096 in
theorem s4254 : lower p643 18284823 5 := by
  exact mapRule move1 closedp640 (by decide) (by decide) r4221
set_option maxRecDepth 4096 in
theorem s4004 : lower p592 18284823 5 := by
  exact mapRule move0 closedp562 (by decide) (by decide) r2558
set_option maxRecDepth 4096 in
theorem s4058 : lower p594 18284823 5 := by
  exact mapRule move6 closedp562 (by decide) (by decide) r2558
set_option maxRecDepth 4096 in
theorem s4357 : lower p698 18284823 5 := by
  exact mapRule move1 closedp686 (by decide) (by decide) r4308
set_option maxRecDepth 4096 in
theorem s4108 : lower p596 18284823 5 := by
  exact mapRule move23 closedp574 (by decide) (by decide) r2604
set_option maxRecDepth 4096 in
theorem s4385 : lower p700 18284823 5 := by
  exact mapRule move10 closedp533 (by decide) (by decide) r912
set_option maxRecDepth 4096 in
theorem s4386 : lower p701 18284823 5 := by
  exact mapRule move24 closedp570 (by decide) (by decide) r2600
set_option maxRecDepth 4096 in
theorem s4388 : lower p703 18284823 5 := by
  exact mapRule move25 closedp575 (by decide) (by decide) r2605
set_option maxRecDepth 4096 in
theorem s4389 : lower p704 18284823 5 := by
  exact mapRule move26 closedp575 (by decide) (by decide) r2605
set_option maxRecDepth 4096 in
theorem s4391 : lower p706 18284823 5 := by
  exact mapRule move0 closedp705 (by decide) (by decide) r4390
set_option maxRecDepth 4096 in
theorem s4393 : lower p708 18284823 5 := by
  exact mapRule move20 closedp570 (by decide) (by decide) r2600
set_option maxRecDepth 4096 in
theorem s4394 : lower p709 18284823 5 := by
  exact mapRule move1 closedp702 (by decide) (by decide) r4387
set_option maxRecDepth 4096 in
theorem s4395 : lower p710 18284823 5 := by
  exact mapRule move21 closedp575 (by decide) (by decide) r2605
set_option maxRecDepth 4096 in
theorem s4396 : lower p711 18284823 5 := by
  exact mapRule move27 closedp575 (by decide) (by decide) r2605
set_option maxRecDepth 4096 in
theorem s4397 : lower p712 18284823 5 := by
  exact mapRule move1 closedp705 (by decide) (by decide) r4390
set_option maxRecDepth 4096 in
theorem s4398 : lower p713 18284823 5 := by
  exact mapRule move6 closedp705 (by decide) (by decide) r4390
set_option maxRecDepth 4096 in
theorem s4399 : lower p714 18284823 5 := by
  exact mapRule move1 closedp707 (by decide) (by decide) r4392
set_option maxRecDepth 4096 in
theorem r4435 : lower p748 18284823 6 := by
  apply branch [p341,p541,p547,p562,p578,p580,p585,p640,p590,p643,p592,p686,p594,p698,p596,p700,p701,p702,p703,p704,p705,p706,p707,p708,p709,p710,p711,p712,p713,p714,p747] (by decide) (by decide) (by decide)
  exact (consLower r584 (consLower s1514 (consLower s2224 (consLower r2558 (consLower s2704 (consLower s2842 (consLower s3248 (consLower r4221 (consLower s3763 (consLower s4254 (consLower s4004 (consLower r4308 (consLower s4058 (consLower s4357 (consLower s4108 (consLower s4385 (consLower s4386 (consLower r4387 (consLower s4388 (consLower s4389 (consLower r4390 (consLower s4391 (consLower r4392 (consLower s4393 (consLower s4394 (consLower s4395 (consLower s4396 (consLower s4397 (consLower s4398 (consLower s4399 (consLower r4434 (emptyLower 18284823 5))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem s1763 : lower p542 18284823 6 := by
  exact mapRule move4 closedp534 (by decide) (by decide) r913
set_option maxRecDepth 4096 in
theorem s2456 : lower p548 18284823 6 := by
  exact mapRule move8 closedp534 (by decide) (by decide) r913
set_option maxRecDepth 4096 in
theorem s2753 : lower p579 18284823 6 := by
  exact mapRule move1 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s2894 : lower p581 18284823 6 := by
  exact mapRule move3 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s3495 : lower p586 18284823 6 := by
  exact mapRule move12 closedp534 (by decide) (by decide) r913
set_option maxRecDepth 4096 in
theorem s3995 : lower p591 18284823 6 := by
  exact mapRule move13 closedp534 (by decide) (by decide) r913
set_option maxRecDepth 4096 in
theorem s4050 : lower p593 18284823 6 := by
  exact mapRule move0 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s4103 : lower p595 18284823 6 := by
  exact mapRule move6 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s4157 : lower p597 18284823 6 := by
  exact mapRule move23 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s4775 : lower p749 18284823 6 := by
  exact mapRule move10 closedp534 (by decide) (by decide) r913
set_option maxRecDepth 4096 in
theorem s4794 : lower p750 18284823 6 := by
  exact mapRule move24 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s4812 : lower p751 18284823 6 := by
  exact mapRule move25 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s4829 : lower p752 18284823 6 := by
  exact mapRule move26 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s5070 : lower p753 18284823 6 := by
  exact mapRule move4 closedp748 (by decide) (by decide) r4435
set_option maxRecDepth 4096 in
theorem s5303 : lower p754 18284823 6 := by
  exact mapRule move12 closedp748 (by decide) (by decide) r4435
set_option maxRecDepth 4096 in
theorem s5317 : lower p755 18284823 6 := by
  exact mapRule move20 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s5330 : lower p756 18284823 6 := by
  exact mapRule move21 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s5342 : lower p757 18284823 6 := by
  exact mapRule move27 closedp577 (by decide) (by decide) r2607
set_option maxRecDepth 4096 in
theorem s5471 : lower p758 18284823 6 := by
  exact mapRule move8 closedp748 (by decide) (by decide) r4435
set_option maxRecDepth 4096 in
theorem s5599 : lower p759 18284823 6 := by
  exact mapRule move13 closedp748 (by decide) (by decide) r4435
set_option maxRecDepth 4096 in
theorem s5726 : lower p760 18284823 6 := by
  exact mapRule move10 closedp748 (by decide) (by decide) r4435
set_option maxRecDepth 4096 in
theorem r5727 : lower p761 18284823 7 := by
  apply branch [p534,p542,p548,p577,p579,p581,p586,p591,p593,p595,p597,p748,p749,p750,p751,p752,p753,p754,p755,p756,p757,p758,p759,p760] (by decide) (by decide) (by decide)
  exact (consLower r913 (consLower s1763 (consLower s2456 (consLower r2607 (consLower s2753 (consLower s2894 (consLower s3495 (consLower s3995 (consLower s4050 (consLower s4103 (consLower s4157 (consLower r4435 (consLower s4775 (consLower s4794 (consLower s4812 (consLower s4829 (consLower s5070 (consLower s5303 (consLower s5317 (consLower s5330 (consLower s5342 (consLower s5471 (consLower s5599 (consLower s5726 (emptyLower 18284823 6)))))))))))))))))))))))))

end K4Orbits

open PEqualNP.CircuitLowerBounds FreeGateElim FreeGateInputs FreeGateCircuit SignedWordPool K4Orbits
def pick (m : Nat) (i : Fin 8) := m.testBit i.val
theorem all8 (P : Input 8 → Prop) (h : ∀ a b c d e f g h : Bool, P ![a,b,c,d,e,f,g,h]) : ∀ x, P x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact h _ _ _ _ _ _ _ _
def state0 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 3 && x 7) || (x 6 && x 7)
def assign0 (r : Row) : Input 8 := ![r.val.testBit 0,false,false,r.val.testBit 1,false,false,r.val.testBit 2,r.val.testBit 3]
theorem start0 (f : Fn (Input 8)) (h : Base 8 f) : pool p761 (liftF assign0 f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · cases b
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (K false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (K true) r = val 4294967295 r)⟩
  · fin_cases i <;> cases s
    · exact ⟨2863311530,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 0 false) r = val 2863311530 r)⟩
    · exact ⟨1431655765,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 0 true) r = val 1431655765 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 1 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 1 true) r = val 4294967295 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 2 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 2 true) r = val 4294967295 r)⟩
    · exact ⟨3435973836,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 3 false) r = val 3435973836 r)⟩
    · exact ⟨858993459,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 3 true) r = val 858993459 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 4 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 4 true) r = val 4294967295 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 5 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 5 true) r = val 4294967295 r)⟩
    · exact ⟨4042322160,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 6 false) r = val 4042322160 r)⟩
    · exact ⟨252645135,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 6 true) r = val 252645135 r)⟩
    · exact ⟨4278255360,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 7 false) r = val 4278255360 r)⟩
    · exact ⟨16711935,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 7 true) r = val 16711935 r)⟩
theorem bound0 (k : ℕ) (h : Build (Base 8) k state0) : 7 ≤ k := by
  have b := mapBuild assign0 h start0
  have e : liftF assign0 state0 = val 4276682472 := funext (by decide : ∀ r : Row, liftF assign0 state0 r = val 4276682472 r)
  rw [e] at b
  have low := r5727 k (fromSame (by decide) (by decide : same 4276682472 18284823) b)
  omega
def state1 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 3 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem bound1 (k : ℕ) (h : Build (Base 8) k state1) : 8 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 5 false h (pick 1) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 5 false) state1 = state0 := funext (all8 _ (by decide))
  have := bound0 m (eq ▸ hb)
  omega
def state2 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem bound2 (k : ℕ) (h : Build (Base 8) k state2) : 9 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 4 false h (pick 128) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 4 false) state2 = state1 := funext (all8 _ (by decide))
  have := bound1 m (eq ▸ hb)
  omega
def state3 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem bound3 (k : ℕ) (h : Build (Base 8) k state3) : 10 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 2 false h (pick 32) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 2 false) state3 = state2 := funext (all8 _ (by decide))
  have := bound2 m (eq ▸ hb)
  omega
def state4 (x : Input 8) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
theorem bound4 (k : ℕ) (h : Build (Base 8) k state4) : 11 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 1 false h (pick 16) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 1 false) state4 = state3 := funext (all8 _ (by decide))
  have := bound3 m (eq ▸ hb)
  omega
def target (x : Input 8) : Bool := decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem targetEq : target = state4 := funext (all8 _ (by decide))
def witness : List Gate := [⟨.or,[1,7]⟩, ⟨.or,[5,6]⟩, ⟨.or,[2,3]⟩, ⟨.or,[9,7]⟩, ⟨.or,[4,9]⟩, ⟨.or,[1,10]⟩, ⟨.or,[3,11]⟩, ⟨.and,[13,11]⟩, ⟨.and,[12,8]⟩, ⟨.and,[0,14]⟩, ⟨.or,[15,16]⟩, ⟨.or,[18,17]⟩]
theorem ok : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩
theorem outputs : ∀ x : Input 8, Circuit.eval ⟨witness,19⟩ (List.ofFn x) = state4 x := all8 _ (by decide)
end PEqualNP.Outside.L_meta_121904
open PEqualNP.Outside.L_meta_121904 PEqualNP.Outside.L_meta_121904.FreeGateCircuit in
theorem PEqualNP.Outside.L_meta_121904 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hg _ he
  by_cases hasNot : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨k,hk,hb⟩ := root 8 gs o hg
    have eq : (fun x : Fin 8 → Bool => PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs,o⟩ (List.ofFn x)) = state4 :=
      funext (fun x => (he x).trans (congrFun targetEq x))
    have low := bound4 k (eq ▸ hb)
    have := cnt_lt hasNot
    exact ⟨witness,19,ok,by change 12 ≤ gs.length; omega,fun x => (outputs x).trans (congrFun targetEq.symm x)⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g h
    obtain ⟨op,ar⟩ := hg g h
    rcases op with a | b | c
    · exact ⟨Or.inl a,ar⟩
    · exact ⟨Or.inr b,ar⟩
    · exact (hasNot ⟨g,h,c⟩).elim
