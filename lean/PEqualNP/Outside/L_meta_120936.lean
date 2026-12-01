import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120936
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


open PEqualNP.Outside.L_meta_120936.FreeGateElim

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


open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_120936.FreeGateElim PEqualNP.Outside.L_meta_120936.FreeGateInputs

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


open PEqualNP.Outside.L_meta_120936.FreeGateElim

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

open PEqualNP.Outside.L_meta_120936.FreeGateElim PEqualNP.Outside.L_meta_120936.SignedWordPool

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

namespace GemOrbits

open PEqualNP.Outside.L_meta_120936.SignedWordPool PEqualNP.Outside.L_meta_120936.SignedTiny
def p0 : List W := [0,16843009,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278124286,4294967295]
def p1 : List W := [0,196611,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294770684,4294967295]
def p2 : List W := [0,327685,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294639610,4294967295]
def p3 : List W := [0,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4294967295]
def p4 : List W := [0,655370,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294311925,4294967295]
def p5 : List W := [0,33686018,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4261281277,4294967295]
def p6 : List W := [0,786444,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294180851,4294967295]
def p7 : List W := [0,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4294967295]
def p8 : List W := [0,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294967295]
def p9 : List W := [0,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294967295]
def p10 : List W := [0,983055,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4293984240,4294967295]
def p11 : List W := [0,50529027,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4244438268,4294967295]
def p12 : List W := [0,983055,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4293984240,4294967295]
def p13 : List W := [0,50529027,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4244438268,4294967295]
def p14 : List W := [0,983055,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4293984240,4294967295]
def p15 : List W := [0,50529027,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4244438268,4294967295]
def p16 : List W := [0,983055,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4293984240,4294967295]
def p17 : List W := [0,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4294967295]
def p18 : List W := [0,983055,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4293984240,4294967295]
def p19 : List W := [0,983055,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4293984240,4294967295]
def p20 : List W := [0,50529027,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4244438268,4294967295]
def p21 : List W := [0,983055,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4293984240,4294967295]
def p22 : List W := [0,50529027,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4244438268,4294967295]
def p23 : List W := [0,983055,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4293984240,4294967295]
def p24 : List W := [0,983055,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4293984240,4294967295]
def p25 : List W := [0,983055,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4293984240,4294967295]
def p26 : List W := [0,983055,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4293984240,4294967295]
def p27 : List W := [0,50529027,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4244438268,4294967295]
def p28 : List W := [0,983055,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4293984240,4294967295]
def p29 : List W := [0,50529027,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4244438268,4294967295]
def p30 : List W := [0,983055,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4293984240,4294967295]
def p31 : List W := [0,50529027,252645135,858993459,1414812756,1431655765,2863311530,2880154539,3435973836,4042322160,4244438268,4294967295]
def p32 : List W := [0,983055,16711935,252645135,858796848,858993459,1431655765,2863311530,3435973836,3436170447,4042322160,4278255360,4293984240,4294967295]
def p33 : List W := [0,983055,16711935,252645135,858993459,859779903,1431655765,2863311530,3435187392,3435973836,4042322160,4278255360,4293984240,4294967295]
def p34 : List W := [0,50529027,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4244438268,4294967295]
def p35 : List W := [0,983055,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4293984240,4294967295]
def p36 : List W := [0,50529027,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4244438268,4294967295]
def p37 : List W := [0,983055,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4293984240,4294967295]
def p38 : List W := [0,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4294967295]
def p39 : List W := [0,983055,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4293984240,4294967295]
def p40 : List W := [0,983055,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4293984240,4294967295]
def p41 : List W := [0,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4294967295]
def p42 : List W := [0,983055,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4293984240,4294967295]
def p43 : List W := [0,983055,16711935,252645135,858993459,1431328080,1431655765,2863311530,2863639215,3435973836,4042322160,4278255360,4293984240,4294967295]
def p44 : List W := [0,983055,16711935,252645135,858993459,1431655765,1432311135,2862656160,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p45 : List W := [0,983055,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p46 : List W := [0,983055,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p47 : List W := [0,983055,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p48 : List W := [0,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294967295]
def p49 : List W := [0,255,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040,4294967295]
def p50 : List W := [0,3855,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294963440,4294967295]
def p51 : List W := [0,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4294967295]
def p52 : List W := [0,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4294967295]
def p53 : List W := [0,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4294967295]
def p54 : List W := [0,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4294967295]
def p55 : List W := [0,13107,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294954188,4294967295]
def p56 : List W := [0,327685,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294639610,4294967295]
def p57 : List W := [0,1114129,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293853166,4294967295]
def p58 : List W := [0,3342387,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4291624908,4294967295]
def p59 : List W := [0,4456516,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4290510779,4294967295]
def p60 : List W := [0,5242960,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4289724335,4294967295]
def p61 : List W := [0,5570645,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4289396650,4294967295]
def p62 : List W := [0,5570645,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4289396650,4294967295]
def p63 : List W := [0,5570645,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4289396650,4294967295]
def p64 : List W := [0,5570645,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4289396650,4294967295]
def p65 : List W := [0,5570645,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4289396650,4294967295]
def p66 : List W := [0,5570645,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4289396650,4294967295]
def p67 : List W := [0,5570645,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4289396650,4294967295]
def p68 : List W := [0,5570645,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4289396650,4294967295]
def p69 : List W := [0,5570645,16711935,252317450,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042649845,4278255360,4289396650,4294967295]
def p70 : List W := [0,5570645,16711935,252645135,257888095,858993459,1431655765,2863311530,3435973836,4037079200,4042322160,4278255360,4289396650,4294967295]
def p71 : List W := [0,5570645,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4289396650,4294967295]
def p72 : List W := [0,5570645,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4289396650,4294967295]
def p73 : List W := [0,5570645,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4289396650,4294967295]
def p74 : List W := [0,5570645,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4289396650,4294967295]
def p75 : List W := [0,5570645,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4289396650,4294967295]
def p76 : List W := [0,5570645,16711935,252645135,857879330,858993459,1431655765,2863311530,3435973836,3437087965,4042322160,4278255360,4289396650,4294967295]
def p77 : List W := [0,5570645,16711935,252645135,858993459,863449975,1431655765,2863311530,3431517320,3435973836,4042322160,4278255360,4289396650,4294967295]
def p78 : List W := [0,5570645,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4289396650,4294967295]
def p79 : List W := [0,5570645,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4289396650,4294967295]
def p80 : List W := [0,5570645,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4289396650,4294967295]
def p81 : List W := [0,5570645,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4289396650,4294967295]
def p82 : List W := [0,5570645,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4289396650,4294967295]
def p83 : List W := [0,5570645,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4289396650,4294967295]
def p84 : List W := [0,5570645,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4289396650,4294967295]
def p85 : List W := [0,5570645,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4289396650,4294967295]
def p86 : List W := [0,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294967295]
def p87 : List W := [0,21845,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294945450,4294967295]
def p88 : List W := [0,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294967295]
def p89 : List W := [0,43690,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294923605,4294967295]
def p90 : List W := [0,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4294967295]
def p91 : List W := [0,52428,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294914867,4294967295]
def p92 : List W := [0,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4294967295]
def p93 : List W := [0,61680,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294905615,4294967295]
def p94 : List W := [0,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4294967295]
def p95 : List W := [0,65280,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294902015,4294967295]
def p96 : List W := [0,16711935,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4278255360,4294967295]
def p97 : List W := [0,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294967295]
def p98 : List W := [0,65535,983055,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760,4294967295]
def p99 : List W := [0,327685,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294639610,4294967295]
def p100 : List W := [0,51,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967244,4294967295]
def p101 : List W := [0,255,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967040,4294967295]
def p102 : List W := [0,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294967295]
def p103 : List W := [0,3855,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294963440,4294967295]
def p104 : List W := [0,13107,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294954188,4294967295]
def p105 : List W := [0,21845,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294945450,4294967295]
def p106 : List W := [0,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p107 : List W := [0,43690,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294923605,4294967295]
def p108 : List W := [0,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4294967295]
def p109 : List W := [0,52428,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294914867,4294967295]
def p110 : List W := [0,13369548,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4281597747,4294967295]
def p111 : List W := [0,61680,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294905615,4294967295]
def p112 : List W := [0,15728880,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4279238415,4294967295]
def p113 : List W := [0,65280,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294902015,4294967295]
def p114 : List W := [0,16384250,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278583045,4294967295]
def p115 : List W := [0,65484,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294901811,4294967295]
def p116 : List W := [0,16711935,16843009,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278124286,4278255360,4294967295]
def p117 : List W := [0,65535,196611,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294770684,4294901760,4294967295]
def p118 : List W := [0,65535,983055,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293984240,4294901760,4294967295]
def p119 : List W := [0,16711935,84215045,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4210752250,4278255360,4294967295]
def p120 : List W := [0,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4294967295]
def p121 : List W := [0,65535,1114129,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4293853166,4294901760,4294967295]
def p122 : List W := [0,65535,2228258,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4292739037,4294901760,4294967295]
def p123 : List W := [0,16711935,67372036,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4227595259,4278255360,4294967295]
def p124 : List W := [0,65535,3145776,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4291821519,4294901760,4294967295]
def p125 : List W := [0,16711935,83887360,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4211079935,4278255360,4294967295]
def p126 : List W := [0,65535,3342336,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4291624959,4294901760,4294967295]
def p127 : List W := [0,16711935,84215045,100599295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4194368000,4210752250,4278255360,4294967295]
def p128 : List W := [0,65535,3342387,3407871,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291559424,4291624908,4294901760,4294967295]
def p129 : List W := [0,65535,3342387,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4291624908,4294901760,4294967295]
def p130 : List W := [0,65535,3342387,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4291624908,4294901760,4294967295]
def p131 : List W := [0,16711935,84215045,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4210752250,4278255360,4294967295]
def p132 : List W := [0,65535,3342387,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4291624908,4294901760,4294967295]
def p133 : List W := [0,16711935,84215045,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4210752250,4278255360,4294967295]
def p134 : List W := [0,65535,3342387,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4291624908,4294901760,4294967295]
def p135 : List W := [0,16711935,84215045,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4210752250,4278255360,4294967295]
def p136 : List W := [0,65535,3342387,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4291624908,4294901760,4294967295]
def p137 : List W := [0,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4294967295]
def p138 : List W := [0,65535,3342387,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4291624908,4294901760,4294967295]
def p139 : List W := [0,65535,3342387,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4291624908,4294901760,4294967295]
def p140 : List W := [0,51,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967244,4294967295]
def p141 : List W := [0,255,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967040,4294967295]
def p142 : List W := [0,1285,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294966010,4294967295]
def p143 : List W := [0,3855,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294963440,4294967295]
def p144 : List W := [0,13107,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294954188,4294967295]
def p145 : List W := [0,21845,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294945450,4294967295]
def p146 : List W := [0,43690,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294923605,4294967295]
def p147 : List W := [0,52428,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294914867,4294967295]
def p148 : List W := [0,61680,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294905615,4294967295]
def p149 : List W := [0,64250,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294903045,4294967295]
def p150 : List W := [0,65280,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294902015,4294967295]
def p151 : List W := [0,65484,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294901811,4294967295]
def p152 : List W := [0,65535,65537,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901758,4294901760,4294967295]
def p153 : List W := [0,65535,196611,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294770684,4294901760,4294967295]
def p154 : List W := [0,65535,327685,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294639610,4294901760,4294967295]
def p155 : List W := [0,65535,983055,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4293984240,4294901760,4294967295]
def p156 : List W := [0,65535,1114129,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4293853166,4294901760,4294967295]
def p157 : List W := [0,65535,2228258,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4292739037,4294901760,4294967295]
def p158 : List W := [0,65535,3145776,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291821519,4294901760,4294967295]
def p159 : List W := [0,65535,3276850,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291690445,4294901760,4294967295]
def p160 : List W := [0,65535,3342336,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4291624959,4294901760,4294967295]
def p161 : List W := [0,65535,3342387,3407871,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291559424,4291624908,4294901760,4294967295]
def p162 : List W := [0,65535,3342387,5570645,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4289396650,4291624908,4294901760,4294967295]
def p163 : List W := [0,65535,3342387,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4291624908,4294901760,4294967295]
def p164 : List W := [0,65535,3342387,13369548,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4281597747,4291624908,4294901760,4294967295]
def p165 : List W := [0,65535,3342387,15728880,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4279238415,4291624908,4294901760,4294967295]
def p166 : List W := [0,65535,3342387,16384250,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278583045,4291624908,4294901760,4294967295]
def p167 : List W := [0,65535,3342387,16711680,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278255615,4291624908,4294901760,4294967295]
def p168 : List W := [0,65535,3342387,16711935,16777215,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278190080,4278255360,4291624908,4294901760,4294967295]
def p169 : List W := [0,65535,3342387,16711935,16843009,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278124286,4278255360,4291624908,4294901760,4294967295]
def p170 : List W := [0,65535,3342387,16711935,50529027,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4244438268,4278255360,4291624908,4294901760,4294967295]
def p171 : List W := [0,16711935,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4278255360,4294967295]
def p172 : List W := [0,65535,3342387,16711935,67372036,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4227595259,4278255360,4291624908,4294901760,4294967295]
def p173 : List W := [0,16711935,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4278255360,4294967295]
def p174 : List W := [0,65535,3342387,16711935,83887360,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4211079935,4278255360,4291624908,4294901760,4294967295]
def p175 : List W := [0,16711935,84215045,252645135,842150450,858993459,1431655765,2863311530,3435973836,3452816845,4042322160,4210752250,4278255360,4294967295]
def p176 : List W := [0,65535,3342387,16711935,84149508,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4210817787,4278255360,4291624908,4294901760,4294967295]
def p177 : List W := [0,16711935,84215045,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4210752250,4278255360,4294967295]
def p178 : List W := [0,65535,3342387,16711935,84213760,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4210753535,4278255360,4291624908,4294901760,4294967295]
def p179 : List W := [0,16711935,50529027,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4244438268,4278255360,4294967295]
def p180 : List W := [0,65535,3342387,16711935,84215045,84279295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210688000,4210752250,4278255360,4291624908,4294901760,4294967295]
def p181 : List W := [0,16711935,252645135,286331153,522133279,858993459,1431655765,2863311530,3435973836,3772834016,4008636142,4042322160,4278255360,4294967295]
def p182 : List W := [0,65535,3342387,16711935,84215045,87491895,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4207475400,4210752250,4278255360,4291624908,4294901760,4294967295]
def p183 : List W := [0,16711935,84215045,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4210752250,4278255360,4294967295]
def p184 : List W := [0,65535,3342387,16711935,84215045,100599295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4194368000,4210752250,4278255360,4291624908,4294901760,4294967295]
def p185 : List W := [0,65535,3342387,16711935,84215045,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4210752250,4278255360,4291624908,4294901760,4294967295]
def p186 : List W := [0,65535,3342387,16711935,84215045,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4210752250,4278255360,4291624908,4294901760,4294967295]
def p187 : List W := [0,65535,3342387,16711935,84215045,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4210752250,4278255360,4291624908,4294901760,4294967295]
def p188 : List W := [0,65535,3342387,16711935,84215045,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4210752250,4278255360,4291624908,4294901760,4294967295]
def p189 : List W := [0,65535,3342387,16711935,84215045,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4210752250,4278255360,4291624908,4294901760,4294967295]
def p190 : List W := [0,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4294967295]
def p191 : List W := [0,65535,3342387,16711935,84215045,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p192 : List W := [0,65535,3342387,16711935,84215045,252645135,255790911,858993459,1431655765,2863311530,3435973836,4039176384,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p193 : List W := [0,65535,3342387,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p194 : List W := [0,65535,3342387,16711935,84215045,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p195 : List W := [0,65535,3342387,16711935,84215045,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p196 : List W := [0,65535,3342387,16711935,84215045,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p197 : List W := [0,65535,3342387,16711935,84215045,252645135,842150450,858993459,1431655765,2863311530,3435973836,3452816845,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p198 : List W := [0,65535,3342387,16711935,84215045,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p199 : List W := [0,65535,3342387,16711935,84215045,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p200 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p201 : List W := [0,16711935,84215045,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p202 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p203 : List W := [0,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p204 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,926365495,1431655765,2863311530,3368601800,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p205 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p206 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p207 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p208 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p209 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1430541636,1431655765,2863311530,2864425659,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p210 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p211 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p212 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1433884023,2861083272,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p213 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p214 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p215 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p216 : List W := [0,65535,3342387,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4291624908,4294901760,4294967295]
def p217 : List W := [0,65535,3342387,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4291624908,4294901760,4294967295]
def p218 : List W := [0,65535,3342387,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4291624908,4294901760,4294967295]
def p219 : List W := [0,65535,3342387,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4291624908,4294901760,4294967295]
def p220 : List W := [0,65535,3342387,16711935,252448524,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042518771,4278255360,4291624908,4294901760,4294967295]
def p221 : List W := [0,65535,3342387,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4291624908,4294901760,4294967295]
def p222 : List W := [0,65535,3342387,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4291624908,4294901760,4294967295]
def p223 : List W := [0,65535,3342387,16711935,252645135,255790911,858993459,1431655765,2863311530,3435973836,4039176384,4042322160,4278255360,4291624908,4294901760,4294967295]
def p224 : List W := [0,65535,3342387,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4291624908,4294901760,4294967295]
def p225 : List W := [0,65535,3342387,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4291624908,4294901760,4294967295]
def p226 : List W := [0,65535,3342387,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4291624908,4294901760,4294967295]
def p227 : List W := [0,16711935,84215045,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4210752250,4278255360,4294967295]
def p228 : List W := [0,65535,3342387,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4291624908,4294901760,4294967295]
def p229 : List W := [0,16711935,84215045,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4210752250,4278255360,4294967295]
def p230 : List W := [0,65535,3342387,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4291624908,4294901760,4294967295]
def p231 : List W := [0,16711935,84215045,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4210752250,4278255360,4294967295]
def p232 : List W := [0,65535,3342387,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4291624908,4294901760,4294967295]
def p233 : List W := [0,16711935,84215045,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4210752250,4278255360,4294967295]
def p234 : List W := [0,65535,3342387,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p235 : List W := [0,65535,3342387,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p236 : List W := [0,65535,3342387,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p237 : List W := [0,65535,3342387,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p238 : List W := [0,65535,3342387,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p239 : List W := [0,65535,3342387,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p240 : List W := [0,65535,3342387,16711935,252645135,858993459,1430541636,1431655765,2863311530,2864425659,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p241 : List W := [0,65535,3342387,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p242 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p243 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1433884023,2861083272,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p244 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p245 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p246 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p247 : List W := [0,65535,3342387,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760,4294967295]
def p248 : List W := [0,85,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967210,4294967295]
def p249 : List W := [0,255,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967040,4294967295]
def p250 : List W := [0,3855,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294963440,4294967295]
def p251 : List W := [0,13107,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294954188,4294967295]
def p252 : List W := [0,21845,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294945450,4294967295]
def p253 : List W := [0,43690,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294923605,4294967295]
def p254 : List W := [0,52428,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294914867,4294967295]
def p255 : List W := [0,61680,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294905615,4294967295]
def p256 : List W := [0,65280,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294902015,4294967295]
def p257 : List W := [0,65450,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294901845,4294967295]
def p258 : List W := [0,65535,327685,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294639610,4294901760,4294967295]
def p259 : List W := [0,65535,983055,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293984240,4294901760,4294967295]
def p260 : List W := [0,65535,1114129,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4293853166,4294901760,4294967295]
def p261 : List W := [0,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4294967295]
def p262 : List W := [0,65535,4456516,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4290510779,4294901760,4294967295]
def p263 : List W := [0,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4294967295]
def p264 : List W := [0,65535,5242960,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4289724335,4294901760,4294967295]
def p265 : List W := [0,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4294967295]
def p266 : List W := [0,65535,5570560,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4289396735,4294901760,4294967295]
def p267 : List W := [0,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4294967295]
def p268 : List W := [0,65535,5570645,5636095,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289331200,4289396650,4294901760,4294967295]
def p269 : List W := [0,65535,5570645,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4289396650,4294901760,4294967295]
def p270 : List W := [0,65535,5570645,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4289396650,4294901760,4294967295]
def p271 : List W := [0,65535,5570645,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4289396650,4294901760,4294967295]
def p272 : List W := [0,65535,5570645,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4289396650,4294901760,4294967295]
def p273 : List W := [0,65535,5570645,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4289396650,4294901760,4294967295]
def p274 : List W := [0,65535,5570645,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4289396650,4294901760,4294967295]
def p275 : List W := [0,65535,5570645,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4289396650,4294901760,4294967295]
def p276 : List W := [0,65535,5570645,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4289396650,4294901760,4294967295]
def p277 : List W := [0,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4294967295]
def p278 : List W := [0,65535,5570645,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4289396650,4294901760,4294967295]
def p279 : List W := [0,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4294967295]
def p280 : List W := [0,65535,5570645,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4289396650,4294901760,4294967295]
def p281 : List W := [0,65535,5570645,16711935,252317450,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042649845,4278255360,4289396650,4294901760,4294967295]
def p282 : List W := [0,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4294967295]
def p283 : List W := [0,65535,5570645,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4289396650,4294901760,4294967295]
def p284 : List W := [0,65535,5570645,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4289396650,4294901760,4294967295]
def p285 : List W := [0,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4294967295]
def p286 : List W := [0,65535,5570645,16711935,252645135,257888095,858993459,1431655765,2863311530,3435973836,4037079200,4042322160,4278255360,4289396650,4294901760,4294967295]
def p287 : List W := [0,65535,5570645,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4289396650,4294901760,4294967295]
def p288 : List W := [0,65535,5570645,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4289396650,4294901760,4294967295]
def p289 : List W := [0,65535,5570645,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4289396650,4294901760,4294967295]
def p290 : List W := [0,65535,5570645,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4289396650,4294901760,4294967295]
def p291 : List W := [0,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4294967295]
def p292 : List W := [0,65535,5570645,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4289396650,4294901760,4294967295]
def p293 : List W := [0,65535,5570645,16711935,252645135,857879330,858993459,1431655765,2863311530,3435973836,3437087965,4042322160,4278255360,4289396650,4294901760,4294967295]
def p294 : List W := [0,65535,5570645,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4289396650,4294901760,4294967295]
def p295 : List W := [0,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4294967295]
def p296 : List W := [0,65535,5570645,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p297 : List W := [0,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4294967295]
def p298 : List W := [0,65535,5570645,16711935,252645135,858993459,863449975,1431655765,2863311530,3431517320,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p299 : List W := [0,65535,5570645,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p300 : List W := [0,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4294967295]
def p301 : List W := [0,65535,5570645,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p302 : List W := [0,65535,5570645,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p303 : List W := [0,65535,5570645,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p304 : List W := [0,65535,5570645,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p305 : List W := [0,65535,5570645,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p306 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p307 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p308 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p309 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p310 : List W := [0,65535,5570645,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760,4294967295]
def p311 : List W := [0,65535,11141290,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4283826005,4294901760,4294967295]
def p312 : List W := [0,65535,13369548,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4281597747,4294901760,4294967295]
def p313 : List W := [0,65535,15728880,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4279238415,4294901760,4294967295]
def p314 : List W := [0,65535,16711680,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4278255615,4294901760,4294967295]
def p315 : List W := [0,65535,16711935,16777215,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760,4294967295]
def p316 : List W := [0,65535,16711935,50529027,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760,4294967295]
def p317 : List W := [0,3855,65535,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294963440,4294967295]
def p318 : List W := [0,65280,65535,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294902015,4294967295]
def p319 : List W := [0,65535,11141290,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4283826005,4294901760,4294967295]
def p320 : List W := [0,65535,13369548,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4281597747,4294901760,4294967295]
def p321 : List W := [0,65535,16384250,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278583045,4294901760,4294967295]
def p322 : List W := [0,65535,16711680,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4278255615,4294901760,4294967295]
def p323 : List W := [0,65535,16711935,16777215,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278190080,4278255360,4294901760,4294967295]
def p324 : List W := [0,65535,16711935,83887360,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4211079935,4278255360,4294901760,4294967295]
def p325 : List W := [0,65535,16711935,84215045,100599295,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4194368000,4210752250,4278255360,4294901760,4294967295]
def p326 : List W := [0,65535,16711935,84215045,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4210752250,4278255360,4294901760,4294967295]
def p327 : List W := [0,65535,16711935,84215045,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4210752250,4278255360,4294901760,4294967295]
def p328 : List W := [0,65535,16711935,84215045,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4210752250,4278255360,4294901760,4294967295]
def p329 : List W := [0,65535,16711935,84215045,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p330 : List W := [0,65535,16711935,84215045,252645135,858993459,926365495,1431655765,2863311530,3368601800,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p331 : List W := [0,65535,16711935,84215045,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p332 : List W := [0,65535,16711935,84215045,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p333 : List W := [0,65535,16711935,84215045,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p334 : List W := [0,65535,16711935,84215045,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4210752250,4278255360,4294901760,4294967295]
def p335 : List W := [0,65535,16711935,168430090,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4126537205,4278255360,4294901760,4294967295]
def p336 : List W := [0,65535,16711935,202116108,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4092851187,4278255360,4294901760,4294967295]
def p337 : List W := [0,65535,16711935,251662080,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4043305215,4278255360,4294901760,4294967295]
def p338 : List W := [0,65535,16711935,252641280,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4042326015,4278255360,4294901760,4294967295]
def p339 : List W := [0,65535,16711935,252645135,252706815,858993459,1431655765,2863311530,3435973836,4042260480,4042322160,4278255360,4294901760,4294967295]
def p340 : List W := [0,65535,16711935,252645135,268374015,858993459,1431655765,2863311530,3435973836,4026593280,4042322160,4278255360,4294901760,4294967295]
def p341 : List W := [0,65535,16711935,252645135,286331153,858993459,1431655765,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760,4294967295]
def p342 : List W := [0,65535,16711935,252645135,572662306,858993459,1431655765,2863311530,3435973836,3722304989,4042322160,4278255360,4294901760,4294967295]
def p343 : List W := [0,65535,16711935,252645135,808464432,858993459,1431655765,2863311530,3435973836,3486502863,4042322160,4278255360,4294901760,4294967295]
def p344 : List W := [0,65535,16711935,252645135,855651072,858993459,1431655765,2863311530,3435973836,3439316223,4042322160,4278255360,4294901760,4294967295]
def p345 : List W := [0,65535,16711935,252645135,858980352,858993459,1431655765,2863311530,3435973836,3435986943,4042322160,4278255360,4294901760,4294967295]
def p346 : List W := [0,65535,16711935,252645135,858993459,859045887,1431655765,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760,4294967295]
def p347 : List W := [0,65535,16711935,252645135,858993459,872363007,1431655765,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760,4294967295]
def p348 : List W := [0,65535,16711935,252645135,858993459,1061109567,1431655765,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760,4294967295]
def p349 : List W := [0,65535,16711935,252645135,858993459,1145324612,1431655765,2863311530,3149642683,3435973836,4042322160,4278255360,4294901760,4294967295]
def p350 : List W := [0,65535,16711935,252645135,858993459,1347440720,1431655765,2863311530,2947526575,3435973836,4042322160,4278255360,4294901760,4294967295]
def p351 : List W := [0,65535,16711935,252645135,858993459,1426085120,1431655765,2863311530,2868882175,3435973836,4042322160,4278255360,4294901760,4294967295]
def p352 : List W := [0,65535,16711935,252645135,858993459,1431633920,1431655765,2863311530,2863333375,3435973836,4042322160,4278255360,4294901760,4294967295]
def p353 : List W := [0,65535,16711935,252645135,858993459,1431655765,1431699455,2863267840,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p354 : List W := [0,65535,16711935,252645135,858993459,1431655765,1442797055,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p355 : List W := [0,65535,16711935,252645135,858993459,1431655765,1600085855,2694881440,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p356 : List W := [0,65535,16711935,252645135,858993459,1431655765,2004318071,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def p357 : List W := [0,65535,16711935,252645135,858993459,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295]
def move0 : Row → Row := ![0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7,0,1,4,5,2,3,6,7]
def move1 : Row → Row := ![0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7,0,4,1,5,2,6,3,7]
def move2 : Row → Row := ![0,2,1,3,4,6,5,7,0,2,1,3,4,6,5,7,0,2,1,3,4,6,5,7,0,2,1,3,4,6,5,7]
def move3 : Row → Row := ![0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7,0,2,4,6,1,3,5,7]
def move4 : Row → Row := ![0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15,0,1,4,5,2,3,6,7,8,9,12,13,10,11,14,15]
def move5 : Row → Row := ![0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15,0,1,8,9,4,5,12,13,2,3,10,11,6,7,14,15]
def move6 : Row → Row := ![0,4,2,6,1,5,3,7,8,12,10,14,9,13,11,15,0,4,2,6,1,5,3,7,8,12,10,14,9,13,11,15]
def move7 : Row → Row := ![0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15,0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15]
def move8 : Row → Row := ![0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7,0,4,2,6,1,5,3,7]
def move9 : Row → Row := ![0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15,16,24,20,28,18,26,22,30,17,25,21,29,19,27,23,31]
def move10 : Row → Row := ![0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15,0,2,4,6,1,3,5,7,8,10,12,14,9,11,13,15]
def move11 : Row → Row := ![0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15,0,4,1,5,2,6,3,7,8,12,9,13,10,14,11,15]
set_option maxRecDepth 4096 in
theorem closedp0 : fullPool p0 := by decide
set_option maxRecDepth 4096 in
theorem closedp102 : fullPool p102 := by decide
set_option maxRecDepth 4096 in
theorem closedp106 : fullPool p106 := by decide
set_option maxRecDepth 4096 in
theorem closedp108 : fullPool p108 := by decide
set_option maxRecDepth 4096 in
theorem closedp11 : fullPool p11 := by decide
set_option maxRecDepth 4096 in
theorem closedp110 : fullPool p110 := by decide
set_option maxRecDepth 4096 in
theorem closedp112 : fullPool p112 := by decide
set_option maxRecDepth 4096 in
theorem closedp114 : fullPool p114 := by decide
set_option maxRecDepth 4096 in
theorem closedp116 : fullPool p116 := by decide
set_option maxRecDepth 4096 in
theorem closedp119 : fullPool p119 := by decide
set_option maxRecDepth 4096 in
theorem closedp120 : fullPool p120 := by decide
set_option maxRecDepth 4096 in
theorem closedp123 : fullPool p123 := by decide
set_option maxRecDepth 4096 in
theorem closedp125 : fullPool p125 := by decide
set_option maxRecDepth 4096 in
theorem closedp127 : fullPool p127 := by decide
set_option maxRecDepth 4096 in
theorem closedp13 : fullPool p13 := by decide
set_option maxRecDepth 4096 in
theorem closedp131 : fullPool p131 := by decide
set_option maxRecDepth 4096 in
theorem closedp133 : fullPool p133 := by decide
set_option maxRecDepth 4096 in
theorem closedp135 : fullPool p135 := by decide
set_option maxRecDepth 4096 in
theorem closedp137 : fullPool p137 := by decide
set_option maxRecDepth 4096 in
theorem closedp140 : fullPool p140 := by decide
set_option maxRecDepth 4096 in
theorem closedp141 : fullPool p141 := by decide
set_option maxRecDepth 4096 in
theorem closedp143 : fullPool p143 := by decide
set_option maxRecDepth 4096 in
theorem closedp146 : fullPool p146 := by decide
set_option maxRecDepth 4096 in
theorem closedp147 : fullPool p147 := by decide
set_option maxRecDepth 4096 in
theorem closedp149 : fullPool p149 := by decide
set_option maxRecDepth 4096 in
theorem closedp15 : fullPool p15 := by decide
set_option maxRecDepth 4096 in
theorem closedp153 : fullPool p153 := by decide
set_option maxRecDepth 4096 in
theorem closedp154 : fullPool p154 := by decide
set_option maxRecDepth 4096 in
theorem closedp155 : fullPool p155 := by decide
set_option maxRecDepth 4096 in
theorem closedp157 : fullPool p157 := by decide
set_option maxRecDepth 4096 in
theorem closedp158 : fullPool p158 := by decide
set_option maxRecDepth 4096 in
theorem closedp159 : fullPool p159 := by decide
set_option maxRecDepth 4096 in
theorem closedp160 : fullPool p160 := by decide
set_option maxRecDepth 4096 in
theorem closedp161 : fullPool p161 := by decide
set_option maxRecDepth 4096 in
theorem closedp163 : fullPool p163 := by decide
set_option maxRecDepth 4096 in
theorem closedp164 : fullPool p164 := by decide
set_option maxRecDepth 4096 in
theorem closedp165 : fullPool p165 := by decide
set_option maxRecDepth 4096 in
theorem closedp166 : fullPool p166 := by decide
set_option maxRecDepth 4096 in
theorem closedp167 : fullPool p167 := by decide
set_option maxRecDepth 4096 in
theorem closedp168 : fullPool p168 := by decide
set_option maxRecDepth 4096 in
theorem closedp17 : fullPool p17 := by decide
set_option maxRecDepth 4096 in
theorem closedp171 : fullPool p171 := by decide
set_option maxRecDepth 4096 in
theorem closedp173 : fullPool p173 := by decide
set_option maxRecDepth 4096 in
theorem closedp175 : fullPool p175 := by decide
set_option maxRecDepth 4096 in
theorem closedp177 : fullPool p177 := by decide
set_option maxRecDepth 4096 in
theorem closedp179 : fullPool p179 := by decide
set_option maxRecDepth 4096 in
theorem closedp18 : fullPool p18 := by decide
set_option maxRecDepth 4096 in
theorem closedp181 : fullPool p181 := by decide
set_option maxRecDepth 4096 in
theorem closedp183 : fullPool p183 := by decide
set_option maxRecDepth 4096 in
theorem closedp184 : fullPool p184 := by decide
set_option maxRecDepth 4096 in
theorem closedp185 : fullPool p185 := by decide
set_option maxRecDepth 4096 in
theorem closedp186 : fullPool p186 := by decide
set_option maxRecDepth 4096 in
theorem closedp187 : fullPool p187 := by decide
set_option maxRecDepth 4096 in
theorem closedp188 : fullPool p188 := by decide
set_option maxRecDepth 4096 in
theorem closedp189 : fullPool p189 := by decide
set_option maxRecDepth 4096 in
theorem closedp190 : fullPool p190 := by decide
set_option maxRecDepth 4096 in
theorem closedp191 : fullPool p191 := by decide
set_option maxRecDepth 4096 in
theorem closedp192 : fullPool p192 := by decide
set_option maxRecDepth 4096 in
theorem closedp193 : fullPool p193 := by decide
set_option maxRecDepth 4096 in
theorem closedp20 : fullPool p20 := by decide
set_option maxRecDepth 4096 in
theorem closedp201 : fullPool p201 := by decide
set_option maxRecDepth 4096 in
theorem closedp202 : fullPool p202 := by decide
set_option maxRecDepth 4096 in
theorem closedp203 : fullPool p203 := by decide
set_option maxRecDepth 4096 in
theorem closedp22 : fullPool p22 := by decide
set_option maxRecDepth 4096 in
theorem closedp227 : fullPool p227 := by decide
set_option maxRecDepth 4096 in
theorem closedp229 : fullPool p229 := by decide
set_option maxRecDepth 4096 in
theorem closedp231 : fullPool p231 := by decide
set_option maxRecDepth 4096 in
theorem closedp233 : fullPool p233 := by decide
set_option maxRecDepth 4096 in
theorem closedp247 : fullPool p247 := by decide
set_option maxRecDepth 4096 in
theorem closedp250 : fullPool p250 := by decide
set_option maxRecDepth 4096 in
theorem closedp252 : fullPool p252 := by decide
set_option maxRecDepth 4096 in
theorem closedp253 : fullPool p253 := by decide
set_option maxRecDepth 4096 in
theorem closedp254 : fullPool p254 := by decide
set_option maxRecDepth 4096 in
theorem closedp258 : fullPool p258 := by decide
set_option maxRecDepth 4096 in
theorem closedp261 : fullPool p261 := by decide
set_option maxRecDepth 4096 in
theorem closedp262 : fullPool p262 := by decide
set_option maxRecDepth 4096 in
theorem closedp263 : fullPool p263 := by decide
set_option maxRecDepth 4096 in
theorem closedp265 : fullPool p265 := by decide
set_option maxRecDepth 4096 in
theorem closedp267 : fullPool p267 := by decide
set_option maxRecDepth 4096 in
theorem closedp269 : fullPool p269 := by decide
set_option maxRecDepth 4096 in
theorem closedp27 : fullPool p27 := by decide
set_option maxRecDepth 4096 in
theorem closedp270 : fullPool p270 := by decide
set_option maxRecDepth 4096 in
theorem closedp271 : fullPool p271 := by decide
set_option maxRecDepth 4096 in
theorem closedp272 : fullPool p272 := by decide
set_option maxRecDepth 4096 in
theorem closedp273 : fullPool p273 := by decide
set_option maxRecDepth 4096 in
theorem closedp275 : fullPool p275 := by decide
set_option maxRecDepth 4096 in
theorem closedp276 : fullPool p276 := by decide
set_option maxRecDepth 4096 in
theorem closedp277 : fullPool p277 := by decide
set_option maxRecDepth 4096 in
theorem closedp278 : fullPool p278 := by decide
set_option maxRecDepth 4096 in
theorem closedp279 : fullPool p279 := by decide
set_option maxRecDepth 4096 in
theorem closedp280 : fullPool p280 := by decide
set_option maxRecDepth 4096 in
theorem closedp281 : fullPool p281 := by decide
set_option maxRecDepth 4096 in
theorem closedp282 : fullPool p282 := by decide
set_option maxRecDepth 4096 in
theorem closedp283 : fullPool p283 := by decide
set_option maxRecDepth 4096 in
theorem closedp284 : fullPool p284 := by decide
set_option maxRecDepth 4096 in
theorem closedp285 : fullPool p285 := by decide
set_option maxRecDepth 4096 in
theorem closedp286 : fullPool p286 := by decide
set_option maxRecDepth 4096 in
theorem closedp287 : fullPool p287 := by decide
set_option maxRecDepth 4096 in
theorem closedp288 : fullPool p288 := by decide
set_option maxRecDepth 4096 in
theorem closedp29 : fullPool p29 := by decide
set_option maxRecDepth 4096 in
theorem closedp291 : fullPool p291 := by decide
set_option maxRecDepth 4096 in
theorem closedp295 : fullPool p295 := by decide
set_option maxRecDepth 4096 in
theorem closedp297 : fullPool p297 := by decide
set_option maxRecDepth 4096 in
theorem closedp299 : fullPool p299 := by decide
set_option maxRecDepth 4096 in
theorem closedp3 : fullPool p3 := by decide
set_option maxRecDepth 4096 in
theorem closedp300 : fullPool p300 := by decide
set_option maxRecDepth 4096 in
theorem closedp31 : fullPool p31 := by decide
set_option maxRecDepth 4096 in
theorem closedp311 : fullPool p311 := by decide
set_option maxRecDepth 4096 in
theorem closedp312 : fullPool p312 := by decide
set_option maxRecDepth 4096 in
theorem closedp313 : fullPool p313 := by decide
set_option maxRecDepth 4096 in
theorem closedp314 : fullPool p314 := by decide
set_option maxRecDepth 4096 in
theorem closedp315 : fullPool p315 := by decide
set_option maxRecDepth 4096 in
theorem closedp317 : fullPool p317 := by decide
set_option maxRecDepth 4096 in
theorem closedp318 : fullPool p318 := by decide
set_option maxRecDepth 4096 in
theorem closedp319 : fullPool p319 := by decide
set_option maxRecDepth 4096 in
theorem closedp320 : fullPool p320 := by decide
set_option maxRecDepth 4096 in
theorem closedp321 : fullPool p321 := by decide
set_option maxRecDepth 4096 in
theorem closedp322 : fullPool p322 := by decide
set_option maxRecDepth 4096 in
theorem closedp323 : fullPool p323 := by decide
set_option maxRecDepth 4096 in
theorem closedp324 : fullPool p324 := by decide
set_option maxRecDepth 4096 in
theorem closedp325 : fullPool p325 := by decide
set_option maxRecDepth 4096 in
theorem closedp326 : fullPool p326 := by decide
set_option maxRecDepth 4096 in
theorem closedp327 : fullPool p327 := by decide
set_option maxRecDepth 4096 in
theorem closedp328 : fullPool p328 := by decide
set_option maxRecDepth 4096 in
theorem closedp329 : fullPool p329 := by decide
set_option maxRecDepth 4096 in
theorem closedp330 : fullPool p330 := by decide
set_option maxRecDepth 4096 in
theorem closedp331 : fullPool p331 := by decide
set_option maxRecDepth 4096 in
theorem closedp332 : fullPool p332 := by decide
set_option maxRecDepth 4096 in
theorem closedp333 : fullPool p333 := by decide
set_option maxRecDepth 4096 in
theorem closedp335 : fullPool p335 := by decide
set_option maxRecDepth 4096 in
theorem closedp336 : fullPool p336 := by decide
set_option maxRecDepth 4096 in
theorem closedp337 : fullPool p337 := by decide
set_option maxRecDepth 4096 in
theorem closedp338 : fullPool p338 := by decide
set_option maxRecDepth 4096 in
theorem closedp34 : fullPool p34 := by decide
set_option maxRecDepth 4096 in
theorem closedp340 : fullPool p340 := by decide
set_option maxRecDepth 4096 in
theorem closedp346 : fullPool p346 := by decide
set_option maxRecDepth 4096 in
theorem closedp347 : fullPool p347 := by decide
set_option maxRecDepth 4096 in
theorem closedp36 : fullPool p36 := by decide
set_option maxRecDepth 4096 in
theorem closedp38 : fullPool p38 := by decide
set_option maxRecDepth 4096 in
theorem closedp41 : fullPool p41 := by decide
set_option maxRecDepth 4096 in
theorem closedp48 : fullPool p48 := by decide
set_option maxRecDepth 4096 in
theorem closedp5 : fullPool p5 := by decide
set_option maxRecDepth 4096 in
theorem closedp50 : fullPool p50 := by decide
set_option maxRecDepth 4096 in
theorem closedp51 : fullPool p51 := by decide
set_option maxRecDepth 4096 in
theorem closedp52 : fullPool p52 := by decide
set_option maxRecDepth 4096 in
theorem closedp53 : fullPool p53 := by decide
set_option maxRecDepth 4096 in
theorem closedp54 : fullPool p54 := by decide
set_option maxRecDepth 4096 in
theorem closedp56 : fullPool p56 := by decide
set_option maxRecDepth 4096 in
theorem closedp59 : fullPool p59 := by decide
set_option maxRecDepth 4096 in
theorem closedp62 : fullPool p62 := by decide
set_option maxRecDepth 4096 in
theorem closedp65 : fullPool p65 := by decide
set_option maxRecDepth 4096 in
theorem closedp66 : fullPool p66 := by decide
set_option maxRecDepth 4096 in
theorem closedp67 : fullPool p67 := by decide
set_option maxRecDepth 4096 in
theorem closedp68 : fullPool p68 := by decide
set_option maxRecDepth 4096 in
theorem closedp69 : fullPool p69 := by decide
set_option maxRecDepth 4096 in
theorem closedp7 : fullPool p7 := by decide
set_option maxRecDepth 4096 in
theorem closedp70 : fullPool p70 := by decide
set_option maxRecDepth 4096 in
theorem closedp71 : fullPool p71 := by decide
set_option maxRecDepth 4096 in
theorem closedp80 : fullPool p80 := by decide
set_option maxRecDepth 4096 in
theorem closedp84 : fullPool p84 := by decide
set_option maxRecDepth 4096 in
theorem closedp86 : fullPool p86 := by decide
set_option maxRecDepth 4096 in
theorem closedp87 : fullPool p87 := by decide
set_option maxRecDepth 4096 in
theorem closedp88 : fullPool p88 := by decide
set_option maxRecDepth 4096 in
theorem closedp89 : fullPool p89 := by decide
set_option maxRecDepth 4096 in
theorem closedp9 : fullPool p9 := by decide
set_option maxRecDepth 4096 in
theorem closedp90 : fullPool p90 := by decide
set_option maxRecDepth 4096 in
theorem closedp91 : fullPool p91 := by decide
set_option maxRecDepth 4096 in
theorem closedp92 : fullPool p92 := by decide
set_option maxRecDepth 4096 in
theorem closedp94 : fullPool p94 := by decide
set_option maxRecDepth 4096 in
theorem closedp96 : fullPool p96 := by decide
set_option maxRecDepth 4096 in
theorem closedp97 : fullPool p97 := by decide
set_option maxRecDepth 4096 in
theorem closedp98 : fullPool p98 := by decide
set_option maxRecDepth 4096 in
theorem closedp99 : fullPool p99 := by decide
set_option maxRecDepth 4096 in
theorem r90 : lower p56 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r91 : lower p9 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r38 : lower p38 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s55 : lower p51 387389207 4 := by
  exact mapRule move1 closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r94 : lower p59 20906303 4 := by
  exact mapRule (pos 0 false) closedp51 (by decide) (by decide) s55
set_option maxRecDepth 4096 in
theorem r17 : lower p17 387389207 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r96 : lower p61 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r97 : lower p62 20906303 4 := by
  exact mapRule (pos 0 false) closedp51 (by decide) (by decide) s55
set_option maxRecDepth 4096 in
theorem r99 : lower p64 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r100 : lower p65 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r101 : lower p66 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s65 : lower p53 387389207 4 := by
  exact mapRule move2 closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r102 : lower p67 20906303 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) s65
set_option maxRecDepth 4096 in
theorem s67 : lower p54 387389207 4 := by
  exact mapRule move3 closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r103 : lower p68 20906303 4 := by
  exact mapRule (pos 0 false) closedp54 (by decide) (by decide) s67
set_option maxRecDepth 4096 in
theorem r104 : lower p69 20906303 4 := by
  exact mapRule (pos 0 false) closedp54 (by decide) (by decide) s67
set_option maxRecDepth 4096 in
theorem r105 : lower p70 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r106 : lower p71 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r114 : lower p79 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r115 : lower p80 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r117 : lower p82 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r118 : lower p83 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r119 : lower p84 20906303 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s92 : lower p57 20906303 4 := by
  exact mapRule move4 closedp56 (by decide) (by decide) r90
set_option maxRecDepth 4096 in
theorem s93 : lower p58 20906303 4 := by
  exact mapRule move4 closedp9 (by decide) (by decide) r91
set_option maxRecDepth 4096 in
theorem s95 : lower p60 20906303 4 := by
  exact mapRule move4 closedp59 (by decide) (by decide) r94
set_option maxRecDepth 4096 in
theorem s98 : lower p63 20906303 4 := by
  exact mapRule move4 closedp62 (by decide) (by decide) r97
set_option maxRecDepth 4096 in
theorem s107 : lower p72 20906303 4 := by
  exact mapRule move4 closedp65 (by decide) (by decide) r100
set_option maxRecDepth 4096 in
theorem s108 : lower p73 20906303 4 := by
  exact mapRule move4 closedp66 (by decide) (by decide) r101
set_option maxRecDepth 4096 in
theorem s109 : lower p74 20906303 4 := by
  exact mapRule move4 closedp67 (by decide) (by decide) r102
set_option maxRecDepth 4096 in
theorem s110 : lower p75 20906303 4 := by
  exact mapRule move4 closedp68 (by decide) (by decide) r103
set_option maxRecDepth 4096 in
theorem s111 : lower p76 20906303 4 := by
  exact mapRule move4 closedp69 (by decide) (by decide) r104
set_option maxRecDepth 4096 in
theorem s112 : lower p77 20906303 4 := by
  exact mapRule move4 closedp70 (by decide) (by decide) r105
set_option maxRecDepth 4096 in
theorem s113 : lower p78 20906303 4 := by
  exact mapRule move4 closedp71 (by decide) (by decide) r106
set_option maxRecDepth 4096 in
theorem s116 : lower p81 20906303 4 := by
  exact mapRule move4 closedp80 (by decide) (by decide) r115
set_option maxRecDepth 4096 in
theorem s120 : lower p85 20906303 4 := by
  exact mapRule move4 closedp84 (by decide) (by decide) r119
set_option maxRecDepth 4096 in
theorem r121 : lower p86 20906303 5 := by
  apply branch [p56,p9,p57,p58,p59,p60,p61,p62,p63,p64,p65,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78,p79,p80,p81,p82,p83,p84,p85] (by decide) (by decide) (by decide)
  exact (consLower r90 (consLower r91 (consLower s92 (consLower s93 (consLower r94 (consLower s95 (consLower r96 (consLower r97 (consLower s98 (consLower r99 (consLower r100 (consLower r101 (consLower r102 (consLower r103 (consLower r104 (consLower r105 (consLower r106 (consLower s107 (consLower s108 (consLower s109 (consLower s110 (consLower s111 (consLower s112 (consLower s113 (consLower r114 (consLower r115 (consLower s116 (consLower r117 (consLower r118 (consLower r119 (consLower s120 (emptyLower 20906303 4))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r122 : lower p87 67383 6 := by
  exact oneRule (i:=1) (b:=false) closedp86 (by decide) (by decide) (by decide) (by decide) (by decide) r121
set_option maxRecDepth 4096 in
theorem r0 : lower p0 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r1 : lower p1 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp0 (by decide) (by decide) (by decide) (by decide) (by decide) r0
set_option maxRecDepth 4096 in
theorem r2 : lower p2 20382007 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r3 : lower p3 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r4 : lower p4 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r5 : lower p5 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r6 : lower p6 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp5 (by decide) (by decide) (by decide) (by decide) (by decide) r5
set_option maxRecDepth 4096 in
theorem r7 : lower p7 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r8 : lower p8 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp7 (by decide) (by decide) (by decide) (by decide) (by decide) r7
set_option maxRecDepth 4096 in
theorem r9 : lower p9 20382007 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r10 : lower p10 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r11 : lower p11 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r12 : lower p12 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp11 (by decide) (by decide) (by decide) (by decide) (by decide) r11
set_option maxRecDepth 4096 in
theorem r13 : lower p13 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r14 : lower p14 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp13 (by decide) (by decide) (by decide) (by decide) (by decide) r13
set_option maxRecDepth 4096 in
theorem s15 : lower p15 387389207 3 := by
  exact mapRule move0 closedp7 (by decide) (by decide) r7
set_option maxRecDepth 4096 in
theorem r16 : lower p16 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp15 (by decide) (by decide) (by decide) (by decide) (by decide) s15
set_option maxRecDepth 4096 in
theorem r18 : lower p18 20382007 4 := by
  exact mapRule (pos 2 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r19 : lower p19 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem s20 : lower p20 387389207 3 := by
  exact mapRule move0 closedp11 (by decide) (by decide) r11
set_option maxRecDepth 4096 in
theorem r21 : lower p21 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp20 (by decide) (by decide) (by decide) (by decide) (by decide) s20
set_option maxRecDepth 4096 in
theorem s22 : lower p22 387389207 3 := by
  exact mapRule move0 closedp13 (by decide) (by decide) r13
set_option maxRecDepth 4096 in
theorem r23 : lower p23 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp22 (by decide) (by decide) (by decide) (by decide) (by decide) s22
set_option maxRecDepth 4096 in
theorem r24 : lower p24 20382007 4 := by
  exact mapRule (pos 2 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r25 : lower p25 20382007 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r26 : lower p26 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r27 : lower p27 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r28 : lower p28 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp27 (by decide) (by decide) (by decide) (by decide) (by decide) r27
set_option maxRecDepth 4096 in
theorem s29 : lower p29 387389207 3 := by
  exact mapRule move0 closedp27 (by decide) (by decide) r27
set_option maxRecDepth 4096 in
theorem r30 : lower p30 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp29 (by decide) (by decide) (by decide) (by decide) (by decide) s29
set_option maxRecDepth 4096 in
theorem r31 : lower p31 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r32 : lower p32 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp31 (by decide) (by decide) (by decide) (by decide) (by decide) r31
set_option maxRecDepth 4096 in
theorem r33 : lower p33 20382007 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r34 : lower p34 387389207 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r35 : lower p35 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp34 (by decide) (by decide) (by decide) (by decide) (by decide) r34
set_option maxRecDepth 4096 in
theorem s36 : lower p36 387389207 3 := by
  exact mapRule move0 closedp34 (by decide) (by decide) r34
set_option maxRecDepth 4096 in
theorem r37 : lower p37 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp36 (by decide) (by decide) (by decide) (by decide) (by decide) s36
set_option maxRecDepth 4096 in
theorem r39 : lower p39 20382007 4 := by
  exact mapRule (pos 2 false) closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r40 : lower p40 20382007 4 := by
  exact mapRule (pos 2 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s41 : lower p41 387389207 4 := by
  exact mapRule move0 closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r42 : lower p42 20382007 4 := by
  exact mapRule (pos 2 false) closedp41 (by decide) (by decide) s41
set_option maxRecDepth 4096 in
theorem r43 : lower p43 20382007 4 := by
  exact mapRule (pos 2 false) closedp41 (by decide) (by decide) s41
set_option maxRecDepth 4096 in
theorem r44 : lower p44 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r45 : lower p45 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r46 : lower p46 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r47 : lower p47 20382007 4 := by
  exact oneRule (i:=0) (b:=false) closedp3 (by decide) (by decide) (by decide) (by decide) (by decide) r3
set_option maxRecDepth 4096 in
theorem r48 : lower p48 20382007 5 := by
  apply branch [p1,p2,p4,p6,p8,p9,p10,p12,p14,p16,p18,p19,p21,p23,p24,p25,p26,p28,p30,p32,p33,p35,p37,p39,p40,p42,p43,p44,p45,p46,p47] (by decide) (by decide) (by decide)
  exact (consLower r1 (consLower r2 (consLower r4 (consLower r6 (consLower r8 (consLower r9 (consLower r10 (consLower r12 (consLower r14 (consLower r16 (consLower r18 (consLower r19 (consLower r21 (consLower r23 (consLower r24 (consLower r25 (consLower r26 (consLower r28 (consLower r30 (consLower r32 (consLower r33 (consLower r35 (consLower r37 (consLower r39 (consLower r40 (consLower r42 (consLower r43 (consLower r44 (consLower r45 (consLower r46 (consLower r47 (emptyLower 20382007 4))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r50 : lower p50 67383 6 := by
  exact oneRule (i:=3) (b:=false) closedp48 (by decide) (by decide) (by decide) (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem r123 : lower p88 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r124 : lower p89 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp88 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r125 : lower p90 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r126 : lower p91 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp90 (by decide) (by decide) (by decide) (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem s173 : lower p97 20382007 5 := by
  exact mapRule move5 closedp48 (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem r174 : lower p98 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp97 (by decide) (by decide) (by decide) (by decide) (by decide) s173
set_option maxRecDepth 4096 in
theorem r175 : lower p99 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r176 : lower p99 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r177 : lower p100 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p99 else p99) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp99
    · exact closedp99
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r175
    · exact r176
set_option maxRecDepth 4096 in
theorem r178 : lower p18 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r179 : lower p18 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r180 : lower p101 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p18 else p18) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp18
    · exact closedp18
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r178
    · exact r179
set_option maxRecDepth 4096 in
theorem r181 : lower p102 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r182 : lower p102 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r183 : lower p103 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p102 else p102) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp102
    · exact closedp102
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r181
    · exact r182
set_option maxRecDepth 4096 in
theorem r372 : lower p88 20906303 5 := by
  exact oneRule (i:=0) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s570 : lower p88 24576375 5 := by
  exact mapRule move11 closedp88 (by decide) (by decide) r372
set_option maxRecDepth 4096 in
theorem r571 : lower p317 67383 5 := by
  exact mapRule (pos 2 false) closedp88 (by decide) (by decide) s570
set_option maxRecDepth 4096 in
theorem r185 : lower p105 67383 5 := by
  exact mapRule (pos 1 false) closedp86 (by decide) (by decide) r121
set_option maxRecDepth 4096 in
theorem s129 : lower p94 20382007 5 := by
  exact mapRule move6 closedp90 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r578 : lower p318 67383 5 := by
  exact mapRule (pos 0 false) closedp94 (by decide) (by decide) s129
set_option maxRecDepth 4096 in
theorem r188 : lower p108 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r189 : lower p108 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r190 : lower p109 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p108 else p108) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp108
    · exact closedp108
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r188
    · exact r189
set_option maxRecDepth 4096 in
theorem r191 : lower p110 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r192 : lower p110 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r193 : lower p111 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p110 else p110) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp110
    · exact closedp110
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r191
    · exact r192
set_option maxRecDepth 4096 in
theorem r195 : lower p112 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s194 : lower p112 20382007 3 := by
  exact mapRule move6 closedp108 (by decide) (by decide) r188
set_option maxRecDepth 4096 in
theorem r196 : lower p113 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p112 else p112) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp112
    · exact closedp112
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s194
    · exact r195
set_option maxRecDepth 4096 in
theorem r197 : lower p114 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r198 : lower p114 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r199 : lower p115 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p114 else p114) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp114
    · exact closedp114
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r197
    · exact r198
set_option maxRecDepth 4096 in
theorem r201 : lower p116 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s200 : lower p116 20382007 3 := by
  exact mapRule move5 closedp99 (by decide) (by decide) r175
set_option maxRecDepth 4096 in
theorem r202 : lower p117 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p116 else p116) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp116
    · exact closedp116
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s200
    · exact r201
set_option maxRecDepth 4096 in
theorem r204 : lower p96 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s203 : lower p96 20382007 3 := by
  exact mapRule move5 closedp18 (by decide) (by decide) r178
set_option maxRecDepth 4096 in
theorem r205 : lower p118 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p96 else p96) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp96
    · exact closedp96
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s203
    · exact r204
set_option maxRecDepth 4096 in
theorem s234 : lower p120 20382007 5 := by
  exact mapRule move7 closedp48 (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem r235 : lower p121 67383 5 := by
  exact mapRule (pos 3 false) closedp120 (by decide) (by decide) s234
set_option maxRecDepth 4096 in
theorem s526 : lower p279 20382007 5 := by
  exact mapRule move7 closedp90 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r590 : lower p324 67383 5 := by
  exact mapRule (pos 0 false) closedp279 (by decide) (by decide) s526
set_option maxRecDepth 4096 in
theorem r237 : lower p123 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r238 : lower p123 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r239 : lower p124 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p123 else p123) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp123
    · exact closedp123
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r237
    · exact r238
set_option maxRecDepth 4096 in
theorem r241 : lower p125 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s240 : lower p125 20382007 3 := by
  exact mapRule move5 closedp123 (by decide) (by decide) r237
set_option maxRecDepth 4096 in
theorem r242 : lower p126 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p125 else p125) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp125
    · exact closedp125
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s240
    · exact r241
set_option maxRecDepth 4096 in
theorem r243 : lower p127 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r244 : lower p127 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r245 : lower p128 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p127 else p127) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp127
    · exact closedp127
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r243
    · exact r244
set_option maxRecDepth 4096 in
theorem r522 : lower p275 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r674 : lower p331 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r249 : lower p131 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r250 : lower p131 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r251 : lower p132 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p131 else p131) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp131
    · exact closedp131
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r249
    · exact r250
set_option maxRecDepth 4096 in
theorem r252 : lower p133 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r253 : lower p133 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r254 : lower p134 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p133 else p133) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp133
    · exact closedp133
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r252
    · exact r253
set_option maxRecDepth 4096 in
theorem r256 : lower p135 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s255 : lower p135 20382007 3 := by
  exact mapRule move5 closedp133 (by decide) (by decide) r252
set_option maxRecDepth 4096 in
theorem r257 : lower p136 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p135 else p135) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp135
    · exact closedp135
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s255
    · exact r256
set_option maxRecDepth 4096 in
theorem r258 : lower p137 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r259 : lower p137 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r260 : lower p138 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p137 else p137) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp137
    · exact closedp137
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r258
    · exact r259
set_option maxRecDepth 4096 in
theorem s213 : lower p119 20382007 4 := by
  exact mapRule move7 closedp18 (by decide) (by decide) r18
set_option maxRecDepth 4096 in
theorem r261 : lower p139 67383 5 := by
  exact oneRule (i:=0) (b:=false) closedp119 (by decide) (by decide) (by decide) (by decide) (by decide) s213
set_option maxRecDepth 4096 in
theorem r262 : lower p140 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp99 (by decide) (by decide) (by decide) (by decide) (by decide) r176
set_option maxRecDepth 4096 in
theorem r263 : lower p141 67383 4 := by
  exact mapRule (pos 0 false) closedp18 (by decide) (by decide) r18
set_option maxRecDepth 4096 in
theorem r266 : lower p143 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp102 (by decide) (by decide) (by decide) (by decide) (by decide) r182
set_option maxRecDepth 4096 in
theorem r186 : lower p106 20382007 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r269 : lower p146 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem r270 : lower p108 20382007 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r271 : lower p147 67383 4 := by
  exact mapRule (pos 0 false) closedp108 (by decide) (by decide) r270
set_option maxRecDepth 4096 in
theorem r272 : lower p110 20382007 4 := by
  exact mapRule (pos 0 false) closedp51 (by decide) (by decide) s55
set_option maxRecDepth 4096 in
theorem r274 : lower p149 67383 4 := by
  exact mapRule (pos 0 false) closedp110 (by decide) (by decide) r272
set_option maxRecDepth 4096 in
theorem r264 : lower p106 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r279 : lower p152 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp106 (by decide) (by decide) (by decide) (by decide) (by decide) r264
set_option maxRecDepth 4096 in
theorem r280 : lower p153 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp116 (by decide) (by decide) (by decide) (by decide) (by decide) r201
set_option maxRecDepth 4096 in
theorem s148 : lower p96 20382007 4 := by
  exact mapRule move5 closedp18 (by decide) (by decide) r18
set_option maxRecDepth 4096 in
theorem r281 : lower p154 67383 4 := by
  exact mapRule (pos 0 false) closedp96 (by decide) (by decide) s148
set_option maxRecDepth 4096 in
theorem r282 : lower p155 67383 4 := by
  exact mapRule (pos 0 false) closedp96 (by decide) (by decide) s148
set_option maxRecDepth 4096 in
theorem r284 : lower p157 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem r285 : lower p123 20382007 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) s65
set_option maxRecDepth 4096 in
theorem r286 : lower p158 67383 4 := by
  exact mapRule (pos 0 false) closedp123 (by decide) (by decide) r285
set_option maxRecDepth 4096 in
theorem r287 : lower p159 67383 4 := by
  exact mapRule (pos 0 false) closedp123 (by decide) (by decide) r285
set_option maxRecDepth 4096 in
theorem s288 : lower p125 20382007 4 := by
  exact mapRule move5 closedp123 (by decide) (by decide) r285
set_option maxRecDepth 4096 in
theorem r289 : lower p160 67383 4 := by
  exact mapRule (pos 0 false) closedp125 (by decide) (by decide) s288
set_option maxRecDepth 4096 in
theorem r290 : lower p161 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp127 (by decide) (by decide) (by decide) (by decide) (by decide) r244
set_option maxRecDepth 4096 in
theorem r291 : lower p162 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem r292 : lower p163 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem r293 : lower p131 20382007 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r294 : lower p164 67383 4 := by
  exact mapRule (pos 0 false) closedp131 (by decide) (by decide) r293
set_option maxRecDepth 4096 in
theorem r295 : lower p133 20382007 4 := by
  exact mapRule (pos 0 false) closedp53 (by decide) (by decide) s65
set_option maxRecDepth 4096 in
theorem r296 : lower p165 67383 4 := by
  exact mapRule (pos 0 false) closedp133 (by decide) (by decide) r295
set_option maxRecDepth 4096 in
theorem r297 : lower p166 67383 4 := by
  exact mapRule (pos 0 false) closedp133 (by decide) (by decide) r295
set_option maxRecDepth 4096 in
theorem s298 : lower p135 20382007 4 := by
  exact mapRule move5 closedp133 (by decide) (by decide) r295
set_option maxRecDepth 4096 in
theorem r299 : lower p167 67383 4 := by
  exact mapRule (pos 0 false) closedp135 (by decide) (by decide) s298
set_option maxRecDepth 4096 in
theorem r300 : lower p137 20382007 4 := by
  exact mapRule (pos 2 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r301 : lower p168 67383 4 := by
  exact mapRule (pos 0 false) closedp137 (by decide) (by decide) r300
set_option maxRecDepth 4096 in
theorem r303 : lower p170 67383 4 := by
  exact mapRule (pos 0 false) closedp119 (by decide) (by decide) s213
set_option maxRecDepth 4096 in
theorem r314 : lower p181 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r315 : lower p182 67383 4 := by
  exact mapRule (pos 1 false) closedp181 (by decide) (by decide) r314
set_option maxRecDepth 4096 in
theorem s316 : lower p183 20382007 4 := by
  exact mapRule move5 closedp137 (by decide) (by decide) r300
set_option maxRecDepth 4096 in
theorem r317 : lower p184 67383 4 := by
  exact mapRule (pos 0 false) closedp183 (by decide) (by decide) s316
set_option maxRecDepth 4096 in
theorem r318 : lower p185 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem s304 : lower p171 20382007 4 := by
  exact mapRule move5 closedp108 (by decide) (by decide) r270
set_option maxRecDepth 4096 in
theorem r319 : lower p186 67383 4 := by
  exact mapRule (pos 0 false) closedp171 (by decide) (by decide) s304
set_option maxRecDepth 4096 in
theorem s306 : lower p173 20382007 4 := by
  exact mapRule move7 closedp108 (by decide) (by decide) r270
set_option maxRecDepth 4096 in
theorem r320 : lower p187 67383 4 := by
  exact mapRule (pos 0 false) closedp173 (by decide) (by decide) s306
set_option maxRecDepth 4096 in
theorem s57 : lower p52 387389207 4 := by
  exact mapRule move8 closedp38 (by decide) (by decide) r38
set_option maxRecDepth 4096 in
theorem r277 : lower p114 20382007 4 := by
  exact mapRule (pos 0 false) closedp52 (by decide) (by decide) s57
set_option maxRecDepth 4096 in
theorem s308 : lower p175 20382007 4 := by
  exact mapRule move5 closedp114 (by decide) (by decide) r277
set_option maxRecDepth 4096 in
theorem r321 : lower p188 67383 4 := by
  exact mapRule (pos 0 false) closedp175 (by decide) (by decide) s308
set_option maxRecDepth 4096 in
theorem s310 : lower p177 20382007 4 := by
  exact mapRule move5 closedp110 (by decide) (by decide) r272
set_option maxRecDepth 4096 in
theorem r322 : lower p189 67383 4 := by
  exact mapRule (pos 0 false) closedp177 (by decide) (by decide) s310
set_option maxRecDepth 4096 in
theorem r323 : lower p190 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r324 : lower p191 67383 4 := by
  exact oneRule (i:=0) (b:=true) closedp190 (by decide) (by decide) (by decide) (by decide) (by decide) r323
set_option maxRecDepth 4096 in
theorem r325 : lower p97 24576375 4 := by
  exact mapRule (pos 2 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r326 : lower p192 67383 4 := by
  exact mapRule (pos 2 false) closedp97 (by decide) (by decide) r325
set_option maxRecDepth 4096 in
theorem r327 : lower p193 67383 4 := by
  exact mapRule (pos 0 false) closedp183 (by decide) (by decide) s316
set_option maxRecDepth 4096 in
theorem r339 : lower p201 20382007 4 := by
  exact mapRule (pos 0 false) closedp17 (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r340 : lower p202 67383 4 := by
  exact mapRule (pos 0 false) closedp201 (by decide) (by decide) r339
set_option maxRecDepth 4096 in
theorem s341 : lower p203 20382007 4 := by
  exact mapRule move7 closedp137 (by decide) (by decide) r300
set_option maxRecDepth 4096 in
theorem r343 : lower p205 67383 4 := by
  exact mapRule (pos 0 false) closedp203 (by decide) (by decide) s341
set_option maxRecDepth 4096 in
theorem r351 : lower p213 67383 4 := by
  exact mapRule (pos 0 false) closedp106 (by decide) (by decide) r186
set_option maxRecDepth 4096 in
theorem s265 : lower p142 67383 4 := by
  exact mapRule move9 closedp140 (by decide) (by decide) r262
set_option maxRecDepth 4096 in
theorem s267 : lower p144 67383 4 := by
  exact mapRule move9 closedp143 (by decide) (by decide) r266
set_option maxRecDepth 4096 in
theorem s268 : lower p145 67383 4 := by
  exact mapRule move9 closedp141 (by decide) (by decide) r263
set_option maxRecDepth 4096 in
theorem s273 : lower p148 67383 4 := by
  exact mapRule move9 closedp147 (by decide) (by decide) r271
set_option maxRecDepth 4096 in
theorem s276 : lower p150 67383 4 := by
  exact mapRule move9 closedp146 (by decide) (by decide) r269
set_option maxRecDepth 4096 in
theorem s278 : lower p151 67383 4 := by
  exact mapRule move9 closedp149 (by decide) (by decide) r274
set_option maxRecDepth 4096 in
theorem s283 : lower p156 67383 4 := by
  exact mapRule move9 closedp154 (by decide) (by decide) r281
set_option maxRecDepth 4096 in
theorem s302 : lower p169 67383 4 := by
  exact mapRule move9 closedp153 (by decide) (by decide) r280
set_option maxRecDepth 4096 in
theorem s305 : lower p172 67383 4 := by
  exact mapRule move9 closedp158 (by decide) (by decide) r286
set_option maxRecDepth 4096 in
theorem s307 : lower p174 67383 4 := by
  exact mapRule move9 closedp157 (by decide) (by decide) r284
set_option maxRecDepth 4096 in
theorem s309 : lower p176 67383 4 := by
  exact mapRule move9 closedp159 (by decide) (by decide) r287
set_option maxRecDepth 4096 in
theorem s311 : lower p178 67383 4 := by
  exact mapRule move9 closedp160 (by decide) (by decide) r289
set_option maxRecDepth 4096 in
theorem s313 : lower p180 67383 4 := by
  exact mapRule move9 closedp161 (by decide) (by decide) r290
set_option maxRecDepth 4096 in
theorem s328 : lower p194 67383 4 := by
  exact mapRule move9 closedp155 (by decide) (by decide) r282
set_option maxRecDepth 4096 in
theorem s329 : lower p195 67383 4 := by
  exact mapRule move9 closedp187 (by decide) (by decide) r320
set_option maxRecDepth 4096 in
theorem s331 : lower p196 67383 4 := by
  exact mapRule move9 closedp186 (by decide) (by decide) r319
set_option maxRecDepth 4096 in
theorem s332 : lower p197 67383 4 := by
  exact mapRule move9 closedp188 (by decide) (by decide) r321
set_option maxRecDepth 4096 in
theorem s334 : lower p198 67383 4 := by
  exact mapRule move9 closedp185 (by decide) (by decide) r318
set_option maxRecDepth 4096 in
theorem s336 : lower p199 67383 4 := by
  exact mapRule move9 closedp189 (by decide) (by decide) r322
set_option maxRecDepth 4096 in
theorem s338 : lower p200 67383 4 := by
  exact mapRule move9 closedp191 (by decide) (by decide) r324
set_option maxRecDepth 4096 in
theorem s342 : lower p204 67383 4 := by
  exact mapRule move9 closedp192 (by decide) (by decide) r326
set_option maxRecDepth 4096 in
theorem s344 : lower p206 67383 4 := by
  exact mapRule move9 closedp165 (by decide) (by decide) r296
set_option maxRecDepth 4096 in
theorem s345 : lower p207 67383 4 := by
  exact mapRule move9 closedp164 (by decide) (by decide) r294
set_option maxRecDepth 4096 in
theorem s346 : lower p208 67383 4 := by
  exact mapRule move9 closedp163 (by decide) (by decide) r292
set_option maxRecDepth 4096 in
theorem s347 : lower p209 67383 4 := by
  exact mapRule move9 closedp166 (by decide) (by decide) r297
set_option maxRecDepth 4096 in
theorem s348 : lower p210 67383 4 := by
  exact mapRule move9 closedp167 (by decide) (by decide) r299
set_option maxRecDepth 4096 in
theorem s349 : lower p211 67383 4 := by
  exact mapRule move9 closedp168 (by decide) (by decide) r301
set_option maxRecDepth 4096 in
theorem s350 : lower p212 67383 4 := by
  exact mapRule move9 closedp184 (by decide) (by decide) r317
set_option maxRecDepth 4096 in
theorem s352 : lower p214 67383 4 := by
  exact mapRule move9 closedp202 (by decide) (by decide) r340
set_option maxRecDepth 4096 in
theorem s353 : lower p215 67383 4 := by
  exact mapRule move9 closedp193 (by decide) (by decide) r327
set_option maxRecDepth 4096 in
theorem r354 : lower p216 67383 5 := by
  apply branch [p140,p141,p142,p143,p144,p145,p146,p147,p148,p149,p150,p151,p152,p153,p154,p155,p156,p157,p158,p159,p160,p161,p162,p163,p164,p165,p166,p167,p168,p169,p170,p172,p174,p176,p178,p180,p182,p184,p185,p186,p187,p188,p189,p191,p192,p193,p194,p195,p196,p197,p198,p199,p200,p202,p204,p205,p206,p207,p208,p209,p210,p211,p212,p213,p214,p215] (by decide) (by decide) (by decide)
  exact (consLower r262 (consLower r263 (consLower s265 (consLower r266 (consLower s267 (consLower s268 (consLower r269 (consLower r271 (consLower s273 (consLower r274 (consLower s276 (consLower s278 (consLower r279 (consLower r280 (consLower r281 (consLower r282 (consLower s283 (consLower r284 (consLower r286 (consLower r287 (consLower r289 (consLower r290 (consLower r291 (consLower r292 (consLower r294 (consLower r296 (consLower r297 (consLower r299 (consLower r301 (consLower s302 (consLower r303 (consLower s305 (consLower s307 (consLower s309 (consLower s311 (consLower s313 (consLower r315 (consLower r317 (consLower r318 (consLower r319 (consLower r320 (consLower r321 (consLower r322 (consLower r324 (consLower r326 (consLower r327 (consLower s328 (consLower s329 (consLower s331 (consLower s332 (consLower s334 (consLower s336 (consLower s338 (consLower r340 (consLower s342 (consLower r343 (consLower s344 (consLower s345 (consLower s346 (consLower s347 (consLower s348 (consLower s349 (consLower s350 (consLower r351 (consLower s352 (consLower s353 (emptyLower 67383 4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r508 : lower p261 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s540 : lower p291 20382007 5 := by
  exact mapRule move6 closedp261 (by decide) (by decide) r508
set_option maxRecDepth 4096 in
theorem r666 : lower p328 67383 5 := by
  exact mapRule (pos 0 false) closedp291 (by decide) (by decide) s540
set_option maxRecDepth 4096 in
theorem r357 : lower p171 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s356 : lower p171 20382007 3 := by
  exact mapRule move5 closedp108 (by decide) (by decide) r188
set_option maxRecDepth 4096 in
theorem r358 : lower p218 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p171 else p171) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp171
    · exact closedp171
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s356
    · exact r357
set_option maxRecDepth 4096 in
theorem r360 : lower p173 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s359 : lower p173 20382007 3 := by
  exact mapRule move7 closedp108 (by decide) (by decide) r188
set_option maxRecDepth 4096 in
theorem r361 : lower p219 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p173 else p173) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp173
    · exact closedp173
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s359
    · exact r360
set_option maxRecDepth 4096 in
theorem r363 : lower p175 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s362 : lower p175 20382007 3 := by
  exact mapRule move5 closedp114 (by decide) (by decide) r197
set_option maxRecDepth 4096 in
theorem r364 : lower p220 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p175 else p175) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp175
    · exact closedp175
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s362
    · exact r363
set_option maxRecDepth 4096 in
theorem r366 : lower p177 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s365 : lower p177 20382007 3 := by
  exact mapRule move5 closedp110 (by decide) (by decide) r191
set_option maxRecDepth 4096 in
theorem r367 : lower p221 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p177 else p177) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp177
    · exact closedp177
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s365
    · exact r366
set_option maxRecDepth 4096 in
theorem r368 : lower p190 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r369 : lower p222 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p190 else p190) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp190
    · exact closedp190
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r368
    · exact r323
set_option maxRecDepth 4096 in
theorem r514 : lower p267 20382007 5 := by
  exact oneRule (i:=2) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem s550 : lower p300 20382007 5 := by
  exact mapRule move7 closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r670 : lower p330 67383 5 := by
  exact mapRule (pos 0 false) closedp300 (by decide) (by decide) s550
set_option maxRecDepth 4096 in
theorem r679 : lower p333 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r373 : lower p225 67383 5 := by
  exact mapRule (pos 1 false) closedp88 (by decide) (by decide) r372
set_option maxRecDepth 4096 in
theorem r657 : lower p326 67383 5 := by
  exact mapRule (pos 0 false) closedp279 (by decide) (by decide) s526
set_option maxRecDepth 4096 in
theorem r376 : lower p227 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s375 : lower p227 20382007 3 := by
  exact mapRule move6 closedp133 (by decide) (by decide) r252
set_option maxRecDepth 4096 in
theorem r377 : lower p228 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p227 else p227) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp227
    · exact closedp227
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s375
    · exact r376
set_option maxRecDepth 4096 in
theorem r379 : lower p229 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s378 : lower p229 20382007 3 := by
  exact mapRule move6 closedp131 (by decide) (by decide) r249
set_option maxRecDepth 4096 in
theorem r380 : lower p230 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p229 else p229) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp229
    · exact closedp229
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s378
    · exact r379
set_option maxRecDepth 4096 in
theorem r382 : lower p231 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s381 : lower p231 20382007 3 := by
  exact mapRule move7 closedp133 (by decide) (by decide) r252
set_option maxRecDepth 4096 in
theorem r383 : lower p232 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p231 else p231) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp231
    · exact closedp231
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s381
    · exact r382
set_option maxRecDepth 4096 in
theorem r385 : lower p233 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s384 : lower p233 20382007 3 := by
  exact mapRule move6 closedp137 (by decide) (by decide) r258
set_option maxRecDepth 4096 in
theorem r386 : lower p234 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p233 else p233) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp233
    · exact closedp233
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s384
    · exact r385
set_option maxRecDepth 4096 in
theorem r387 : lower p201 20382007 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r388 : lower p201 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r389 : lower p235 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p201 else p201) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp201
    · exact closedp201
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact r387
    · exact r388
set_option maxRecDepth 4096 in
theorem r391 : lower p203 1376277 3 := by
  exact terminal twoOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s390 : lower p203 20382007 3 := by
  exact mapRule move7 closedp137 (by decide) (by decide) r258
set_option maxRecDepth 4096 in
theorem r392 : lower p236 67383 5 := by
  apply twoRule (i:=0) (q:=fun b => if b then p203 else p203) (u:=fun b => if b then 1376277 else 20382007)
  · intro b; cases b
    · exact closedp203
    · exact closedp203
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b; cases b
    · exact s390
    · exact r391
set_option maxRecDepth 4096 in
theorem r393 : lower p237 67383 5 := by
  exact mapRule (pos 1 false) closedp88 (by decide) (by decide) r372
set_option maxRecDepth 4096 in
theorem r582 : lower p320 67383 5 := by
  exact mapRule (pos 0 false) closedp261 (by decide) (by decide) r508
set_option maxRecDepth 4096 in
theorem r581 : lower p319 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r510 : lower p263 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp53 (by decide) (by decide) (by decide) (by decide) (by decide) s65
set_option maxRecDepth 4096 in
theorem r584 : lower p321 67383 5 := by
  exact mapRule (pos 0 false) closedp263 (by decide) (by decide) r510
set_option maxRecDepth 4096 in
theorem s512 : lower p265 20382007 5 := by
  exact mapRule move5 closedp263 (by decide) (by decide) r510
set_option maxRecDepth 4096 in
theorem r585 : lower p322 67383 5 := by
  exact mapRule (pos 0 false) closedp265 (by decide) (by decide) s512
set_option maxRecDepth 4096 in
theorem r586 : lower p323 67383 5 := by
  exact mapRule (pos 0 false) closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem s533 : lower p285 20382007 5 := by
  exact mapRule move5 closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r654 : lower p325 67383 5 := by
  exact mapRule (pos 0 false) closedp285 (by decide) (by decide) s533
set_option maxRecDepth 4096 in
theorem r677 : lower p332 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r547 : lower p297 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp17 (by decide) (by decide) (by decide) (by decide) (by decide) r17
set_option maxRecDepth 4096 in
theorem r669 : lower p329 67383 5 := by
  exact mapRule (pos 0 false) closedp297 (by decide) (by decide) r547
set_option maxRecDepth 4096 in
theorem r661 : lower p327 67383 5 := by
  exact mapRule (pos 0 false) closedp285 (by decide) (by decide) s533
set_option maxRecDepth 4096 in
theorem s184 : lower p104 67383 5 := by
  exact mapRule move9 closedp317 (by decide) (by decide) r571
set_option maxRecDepth 4096 in
theorem s187 : lower p107 67383 5 := by
  exact mapRule move9 closedp318 (by decide) (by decide) r578
set_option maxRecDepth 4096 in
theorem s236 : lower p122 67383 5 := by
  exact mapRule move9 closedp324 (by decide) (by decide) r590
set_option maxRecDepth 4096 in
theorem s247 : lower p129 67383 5 := by
  exact mapRule move9 closedp275 (by decide) (by decide) r522
set_option maxRecDepth 4096 in
theorem s248 : lower p130 67383 5 := by
  exact mapRule move9 closedp331 (by decide) (by decide) r674
set_option maxRecDepth 4096 in
theorem s355 : lower p217 67383 5 := by
  exact mapRule move9 closedp328 (by decide) (by decide) r666
set_option maxRecDepth 4096 in
theorem s370 : lower p223 67383 5 := by
  exact mapRule move9 closedp330 (by decide) (by decide) r670
set_option maxRecDepth 4096 in
theorem s371 : lower p224 67383 5 := by
  exact mapRule move9 closedp333 (by decide) (by decide) r679
set_option maxRecDepth 4096 in
theorem s374 : lower p226 67383 5 := by
  exact mapRule move9 closedp326 (by decide) (by decide) r657
set_option maxRecDepth 4096 in
theorem s425 : lower p238 67383 5 := by
  exact mapRule move9 closedp320 (by decide) (by decide) r582
set_option maxRecDepth 4096 in
theorem s456 : lower p239 67383 5 := by
  exact mapRule move9 closedp319 (by decide) (by decide) r581
set_option maxRecDepth 4096 in
theorem s457 : lower p240 67383 5 := by
  exact mapRule move9 closedp321 (by decide) (by decide) r584
set_option maxRecDepth 4096 in
theorem s487 : lower p241 67383 5 := by
  exact mapRule move9 closedp322 (by decide) (by decide) r585
set_option maxRecDepth 4096 in
theorem s488 : lower p242 67383 5 := by
  exact mapRule move9 closedp323 (by decide) (by decide) r586
set_option maxRecDepth 4096 in
theorem s489 : lower p243 67383 5 := by
  exact mapRule move9 closedp325 (by decide) (by decide) r654
set_option maxRecDepth 4096 in
theorem s490 : lower p244 67383 5 := by
  exact mapRule move9 closedp332 (by decide) (by decide) r677
set_option maxRecDepth 4096 in
theorem s491 : lower p245 67383 5 := by
  exact mapRule move9 closedp329 (by decide) (by decide) r669
set_option maxRecDepth 4096 in
theorem s492 : lower p246 67383 5 := by
  exact mapRule move9 closedp327 (by decide) (by decide) r661
set_option maxRecDepth 4096 in
theorem r493 : lower p247 67383 6 := by
  apply branch [p100,p101,p103,p104,p105,p107,p109,p111,p113,p115,p117,p118,p121,p122,p124,p126,p128,p129,p130,p132,p134,p136,p138,p139,p216,p217,p218,p219,p220,p221,p222,p223,p224,p225,p226,p228,p230,p232,p234,p235,p236,p237,p238,p239,p240,p241,p242,p243,p244,p245,p246] (by decide) (by decide) (by decide)
  exact (consLower r177 (consLower r180 (consLower r183 (consLower s184 (consLower r185 (consLower s187 (consLower r190 (consLower r193 (consLower r196 (consLower r199 (consLower r202 (consLower r205 (consLower r235 (consLower s236 (consLower r239 (consLower r242 (consLower r245 (consLower s247 (consLower s248 (consLower r251 (consLower r254 (consLower r257 (consLower r260 (consLower r261 (consLower r354 (consLower s355 (consLower r358 (consLower r361 (consLower r364 (consLower r367 (consLower r369 (consLower s370 (consLower s371 (consLower r373 (consLower s374 (consLower r377 (consLower r380 (consLower r383 (consLower r386 (consLower r389 (consLower r392 (consLower r393 (consLower s425 (consLower s456 (consLower s457 (consLower s487 (consLower s488 (consLower s489 (consLower s490 (consLower s491 (consLower s492 (emptyLower 67383 5))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r494 : lower p248 67383 5 := by
  exact mapRule (pos 0 false) closedp48 (by decide) (by decide) r48
set_option maxRecDepth 4096 in
theorem r499 : lower p252 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r496 : lower p102 20906303 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem r497 : lower p250 67383 5 := by
  exact oneRule (i:=1) (b:=false) closedp102 (by decide) (by decide) (by decide) (by decide) (by decide) r496
set_option maxRecDepth 4096 in
theorem r500 : lower p253 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r501 : lower p254 67383 5 := by
  exact mapRule (pos 0 false) closedp90 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r504 : lower p257 67383 5 := by
  exact mapRule (pos 0 false) closedp94 (by decide) (by decide) s129
set_option maxRecDepth 4096 in
theorem r505 : lower p258 67383 5 := by
  exact mapRule (pos 0 false) closedp97 (by decide) (by decide) s173
set_option maxRecDepth 4096 in
theorem r536 : lower p288 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r509 : lower p262 67383 5 := by
  exact mapRule (pos 0 false) closedp261 (by decide) (by decide) r508
set_option maxRecDepth 4096 in
theorem r513 : lower p266 67383 5 := by
  exact mapRule (pos 0 false) closedp265 (by decide) (by decide) s512
set_option maxRecDepth 4096 in
theorem r515 : lower p268 67383 5 := by
  exact mapRule (pos 0 false) closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r516 : lower p269 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r517 : lower p270 67383 5 := by
  exact mapRule (pos 0 false) closedp261 (by decide) (by decide) r508
set_option maxRecDepth 4096 in
theorem r518 : lower p271 67383 5 := by
  exact mapRule (pos 0 false) closedp263 (by decide) (by decide) r510
set_option maxRecDepth 4096 in
theorem r519 : lower p272 67383 5 := by
  exact mapRule (pos 0 false) closedp265 (by decide) (by decide) s512
set_option maxRecDepth 4096 in
theorem r520 : lower p273 67383 5 := by
  exact mapRule (pos 0 false) closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r521 : lower p274 67383 5 := by
  exact mapRule (pos 0 false) closedp120 (by decide) (by decide) s234
set_option maxRecDepth 4096 in
theorem r523 : lower p276 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem s524 : lower p277 20382007 5 := by
  exact mapRule move5 closedp90 (by decide) (by decide) r125
set_option maxRecDepth 4096 in
theorem r525 : lower p278 67383 5 := by
  exact mapRule (pos 0 false) closedp277 (by decide) (by decide) s524
set_option maxRecDepth 4096 in
theorem r527 : lower p280 67383 5 := by
  exact mapRule (pos 0 false) closedp279 (by decide) (by decide) s526
set_option maxRecDepth 4096 in
theorem r528 : lower p281 67383 5 := by
  exact mapRule (pos 0 false) closedp279 (by decide) (by decide) s526
set_option maxRecDepth 4096 in
theorem r127 : lower p92 20382007 5 := by
  exact oneRule (i:=0) (b:=false) closedp51 (by decide) (by decide) (by decide) (by decide) (by decide) s55
set_option maxRecDepth 4096 in
theorem s529 : lower p282 20382007 5 := by
  exact mapRule move5 closedp92 (by decide) (by decide) r127
set_option maxRecDepth 4096 in
theorem r530 : lower p283 67383 5 := by
  exact mapRule (pos 0 false) closedp282 (by decide) (by decide) s529
set_option maxRecDepth 4096 in
theorem r312 : lower p179 24576375 4 := by
  exact terminal threeOK (by decide) (by decide)
set_option maxRecDepth 4096 in
theorem s531 : lower p190 20906303 4 := by
  exact mapRule move10 closedp179 (by decide) (by decide) r312
set_option maxRecDepth 4096 in
theorem r532 : lower p284 67383 5 := by
  exact oneRule (i:=1) (b:=false) closedp190 (by decide) (by decide) (by decide) (by decide) (by decide) s531
set_option maxRecDepth 4096 in
theorem r534 : lower p286 67383 5 := by
  exact mapRule (pos 0 false) closedp285 (by decide) (by decide) s533
set_option maxRecDepth 4096 in
theorem r535 : lower p287 67383 5 := by
  exact mapRule (pos 0 false) closedp285 (by decide) (by decide) s533
set_option maxRecDepth 4096 in
theorem r549 : lower p299 67383 5 := by
  exact mapRule (pos 0 false) closedp297 (by decide) (by decide) r547
set_option maxRecDepth 4096 in
theorem r551 : lower p301 67383 5 := by
  exact mapRule (pos 0 false) closedp300 (by decide) (by decide) s550
set_option maxRecDepth 4096 in
theorem r557 : lower p307 67383 5 := by
  exact mapRule (pos 0 false) closedp88 (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem s495 : lower p249 67383 5 := by
  exact mapRule move9 closedp252 (by decide) (by decide) r499
set_option maxRecDepth 4096 in
theorem s498 : lower p251 67383 5 := by
  exact mapRule move9 closedp250 (by decide) (by decide) r497
set_option maxRecDepth 4096 in
theorem s502 : lower p255 67383 5 := by
  exact mapRule move9 closedp254 (by decide) (by decide) r501
set_option maxRecDepth 4096 in
theorem s503 : lower p256 67383 5 := by
  exact mapRule move9 closedp253 (by decide) (by decide) r500
set_option maxRecDepth 4096 in
theorem s506 : lower p259 67383 5 := by
  exact mapRule move9 closedp288 (by decide) (by decide) r536
set_option maxRecDepth 4096 in
theorem s507 : lower p260 67383 5 := by
  exact mapRule move9 closedp258 (by decide) (by decide) r505
set_option maxRecDepth 4096 in
theorem s511 : lower p264 67383 5 := by
  exact mapRule move9 closedp262 (by decide) (by decide) r509
set_option maxRecDepth 4096 in
theorem s537 : lower p289 67383 5 := by
  exact mapRule move9 closedp280 (by decide) (by decide) r527
set_option maxRecDepth 4096 in
theorem s539 : lower p290 67383 5 := by
  exact mapRule move9 closedp278 (by decide) (by decide) r525
set_option maxRecDepth 4096 in
theorem s541 : lower p292 67383 5 := by
  exact mapRule move9 closedp276 (by decide) (by decide) r523
set_option maxRecDepth 4096 in
theorem s542 : lower p293 67383 5 := by
  exact mapRule move9 closedp281 (by decide) (by decide) r528
set_option maxRecDepth 4096 in
theorem s544 : lower p294 67383 5 := by
  exact mapRule move9 closedp283 (by decide) (by decide) r530
set_option maxRecDepth 4096 in
theorem s546 : lower p296 67383 5 := by
  exact mapRule move9 closedp284 (by decide) (by decide) r532
set_option maxRecDepth 4096 in
theorem s548 : lower p298 67383 5 := by
  exact mapRule move9 closedp286 (by decide) (by decide) r534
set_option maxRecDepth 4096 in
theorem s552 : lower p302 67383 5 := by
  exact mapRule move9 closedp271 (by decide) (by decide) r518
set_option maxRecDepth 4096 in
theorem s553 : lower p303 67383 5 := by
  exact mapRule move9 closedp270 (by decide) (by decide) r517
set_option maxRecDepth 4096 in
theorem s554 : lower p304 67383 5 := by
  exact mapRule move9 closedp269 (by decide) (by decide) r516
set_option maxRecDepth 4096 in
theorem s555 : lower p305 67383 5 := by
  exact mapRule move9 closedp272 (by decide) (by decide) r519
set_option maxRecDepth 4096 in
theorem s556 : lower p306 67383 5 := by
  exact mapRule move9 closedp273 (by decide) (by decide) r520
set_option maxRecDepth 4096 in
theorem s558 : lower p308 67383 5 := by
  exact mapRule move9 closedp299 (by decide) (by decide) r549
set_option maxRecDepth 4096 in
theorem s559 : lower p309 67383 5 := by
  exact mapRule move9 closedp287 (by decide) (by decide) r535
set_option maxRecDepth 4096 in
theorem r560 : lower p310 67383 6 := by
  apply branch [p248,p249,p250,p251,p252,p253,p254,p255,p256,p257,p258,p259,p260,p129,p262,p264,p266,p268,p269,p270,p271,p272,p273,p274,p275,p276,p278,p280,p281,p283,p284,p286,p287,p288,p289,p290,p292,p293,p294,p296,p298,p299,p301,p302,p303,p304,p305,p306,p307,p308,p309] (by decide) (by decide) (by decide)
  exact (consLower r494 (consLower s495 (consLower r497 (consLower s498 (consLower r499 (consLower r500 (consLower r501 (consLower s502 (consLower s503 (consLower r504 (consLower r505 (consLower s506 (consLower s507 (consLower s247 (consLower r509 (consLower s511 (consLower r513 (consLower r515 (consLower r516 (consLower r517 (consLower r518 (consLower r519 (consLower r520 (consLower r521 (consLower r522 (consLower r523 (consLower r525 (consLower r527 (consLower r528 (consLower r530 (consLower r532 (consLower r534 (consLower r535 (consLower r536 (consLower s537 (consLower s539 (consLower s541 (consLower s542 (consLower s544 (consLower s546 (consLower s548 (consLower r549 (consLower r551 (consLower s552 (consLower s553 (consLower s554 (consLower s555 (consLower s556 (consLower r557 (consLower s558 (consLower s559 (emptyLower 67383 5))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 4096 in
theorem r561 : lower p311 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp88 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r562 : lower p312 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp261 (by decide) (by decide) (by decide) (by decide) (by decide) r508
set_option maxRecDepth 4096 in
theorem r563 : lower p313 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp263 (by decide) (by decide) (by decide) (by decide) (by decide) r510
set_option maxRecDepth 4096 in
theorem r564 : lower p314 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp265 (by decide) (by decide) (by decide) (by decide) (by decide) s512
set_option maxRecDepth 4096 in
theorem r565 : lower p315 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp267 (by decide) (by decide) (by decide) (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r566 : lower p316 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp120 (by decide) (by decide) (by decide) (by decide) (by decide) s234
set_option maxRecDepth 4096 in
theorem r681 : lower p335 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp88 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem r682 : lower p336 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp277 (by decide) (by decide) (by decide) (by decide) (by decide) s524
set_option maxRecDepth 4096 in
theorem r683 : lower p337 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp279 (by decide) (by decide) (by decide) (by decide) (by decide) s526
set_option maxRecDepth 4096 in
theorem r684 : lower p338 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp282 (by decide) (by decide) (by decide) (by decide) (by decide) s529
set_option maxRecDepth 4096 in
theorem s545 : lower p295 20382007 5 := by
  exact mapRule move6 closedp267 (by decide) (by decide) r514
set_option maxRecDepth 4096 in
theorem r718 : lower p346 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp295 (by decide) (by decide) (by decide) (by decide) (by decide) s545
set_option maxRecDepth 4096 in
theorem r712 : lower p340 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp285 (by decide) (by decide) (by decide) (by decide) (by decide) s533
set_option maxRecDepth 4096 in
theorem r719 : lower p347 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp297 (by decide) (by decide) (by decide) (by decide) (by decide) r547
set_option maxRecDepth 4096 in
theorem r720 : lower p348 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp300 (by decide) (by decide) (by decide) (by decide) (by decide) s550
set_option maxRecDepth 4096 in
theorem r726 : lower p354 67383 6 := by
  exact oneRule (i:=0) (b:=false) closedp88 (by decide) (by decide) (by decide) (by decide) (by decide) r123
set_option maxRecDepth 4096 in
theorem s49 : lower p49 67383 6 := by
  exact mapRule move9 closedp87 (by decide) (by decide) r122
set_option maxRecDepth 4096 in
theorem s89 : lower p55 67383 6 := by
  exact mapRule move9 closedp50 (by decide) (by decide) r50
set_option maxRecDepth 4096 in
theorem s128 : lower p93 67383 6 := by
  exact mapRule move9 closedp91 (by decide) (by decide) r126
set_option maxRecDepth 4096 in
theorem s130 : lower p95 67383 6 := by
  exact mapRule move9 closedp89 (by decide) (by decide) r124
set_option maxRecDepth 4096 in
theorem s680 : lower p334 67383 6 := by
  exact mapRule move9 closedp247 (by decide) (by decide) r493
set_option maxRecDepth 4096 in
theorem s711 : lower p339 67383 6 := by
  exact mapRule move9 closedp346 (by decide) (by decide) r718
set_option maxRecDepth 4096 in
theorem s713 : lower p341 67383 6 := by
  exact mapRule move9 closedp98 (by decide) (by decide) r174
set_option maxRecDepth 4096 in
theorem s714 : lower p342 67383 6 := by
  exact mapRule move9 closedp337 (by decide) (by decide) r683
set_option maxRecDepth 4096 in
theorem s715 : lower p343 67383 6 := by
  exact mapRule move9 closedp336 (by decide) (by decide) r682
set_option maxRecDepth 4096 in
theorem s716 : lower p344 67383 6 := by
  exact mapRule move9 closedp335 (by decide) (by decide) r681
set_option maxRecDepth 4096 in
theorem s717 : lower p345 67383 6 := by
  exact mapRule move9 closedp338 (by decide) (by decide) r684
set_option maxRecDepth 4096 in
theorem s721 : lower p349 67383 6 := by
  exact mapRule move9 closedp313 (by decide) (by decide) r563
set_option maxRecDepth 4096 in
theorem s722 : lower p350 67383 6 := by
  exact mapRule move9 closedp312 (by decide) (by decide) r562
set_option maxRecDepth 4096 in
theorem s723 : lower p351 67383 6 := by
  exact mapRule move9 closedp311 (by decide) (by decide) r561
set_option maxRecDepth 4096 in
theorem s724 : lower p352 67383 6 := by
  exact mapRule move9 closedp314 (by decide) (by decide) r564
set_option maxRecDepth 4096 in
theorem s725 : lower p353 67383 6 := by
  exact mapRule move9 closedp315 (by decide) (by decide) r565
set_option maxRecDepth 4096 in
theorem s727 : lower p355 67383 6 := by
  exact mapRule move9 closedp347 (by decide) (by decide) r719
set_option maxRecDepth 4096 in
theorem s728 : lower p356 67383 6 := by
  exact mapRule move9 closedp340 (by decide) (by decide) r712
set_option maxRecDepth 4096 in
theorem r729 : lower p357 67383 7 := by
  apply branch [p49,p50,p55,p87,p89,p91,p93,p95,p98,p247,p310,p311,p312,p313,p314,p315,p316,p334,p335,p336,p337,p338,p339,p340,p341,p342,p343,p344,p345,p346,p347,p348,p349,p350,p351,p352,p353,p354,p355,p356] (by decide) (by decide) (by decide)
  exact (consLower s49 (consLower r50 (consLower s89 (consLower r122 (consLower r124 (consLower r126 (consLower s128 (consLower s130 (consLower r174 (consLower r493 (consLower r560 (consLower r561 (consLower r562 (consLower r563 (consLower r564 (consLower r565 (consLower r566 (consLower s680 (consLower r681 (consLower r682 (consLower r683 (consLower r684 (consLower s711 (consLower r712 (consLower s713 (consLower s714 (consLower s715 (consLower s716 (consLower s717 (consLower r718 (consLower r719 (consLower r720 (consLower s721 (consLower s722 (consLower s723 (consLower s724 (consLower s725 (consLower r726 (consLower s727 (consLower s728 (emptyLower 67383 6)))))))))))))))))))))))))))))))))))))))))

end GemOrbits

open PEqualNP.CircuitLowerBounds FreeGateElim FreeGateInputs FreeGateCircuit SignedWordPool GemOrbits
def pick (m : Nat) (i : Fin 8) := m.testBit i.val
theorem all8 (P : Input 8 → Prop) (h : ∀ a b c d e f g h : Bool, P ![a,b,c,d,e,f,g,h]) : ∀ x, P x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact h _ _ _ _ _ _ _ _
def state0 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 3 && x 5) || (x 0 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def assign0 (r : Row) : Input 8 := ![r.val.testBit 4,false,false,r.val.testBit 2,r.val.testBit 0,r.val.testBit 3,false,r.val.testBit 1]
theorem start0 (f : Fn (Input 8)) (h : Base 8 f) : pool p357 (liftF assign0 f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · cases b
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (K false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (K true) r = val 4294967295 r)⟩
  · fin_cases i <;> cases s
    · exact ⟨4294901760,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 0 false) r = val 4294901760 r)⟩
    · exact ⟨65535,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 0 true) r = val 65535 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 1 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 1 true) r = val 4294967295 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 2 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 2 true) r = val 4294967295 r)⟩
    · exact ⟨4042322160,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 3 false) r = val 4042322160 r)⟩
    · exact ⟨252645135,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 3 true) r = val 252645135 r)⟩
    · exact ⟨2863311530,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 4 false) r = val 2863311530 r)⟩
    · exact ⟨1431655765,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 4 true) r = val 1431655765 r)⟩
    · exact ⟨4278255360,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 5 false) r = val 4278255360 r)⟩
    · exact ⟨16711935,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 5 true) r = val 16711935 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 6 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 6 true) r = val 4294967295 r)⟩
    · exact ⟨3435973836,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 7 false) r = val 3435973836 r)⟩
    · exact ⟨858993459,by decide,funext (by decide : ∀ r : Row, liftF assign0 (lit 7 true) r = val 858993459 r)⟩
theorem bound0 (k : ℕ) (h : Build (Base 8) k state0) : 7 ≤ k := by
  have b := mapBuild assign0 h start0
  have e : liftF assign0 state0 = val 4294899912 := funext (by decide : ∀ r : Row, liftF assign0 state0 r = val 4294899912 r)
  rw [e] at b
  have low := r729 k (fromSame (by decide) (by decide : same 4294899912 67383) b)
  omega
def state1 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 3 && x 5) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
theorem bound1 (k : ℕ) (h : Build (Base 8) k state1) : 8 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 1 false h (pick 16) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 1 false) state1 = state0 := funext (all8 _ (by decide))
  have := bound0 m (eq ▸ hb)
  omega
def state2 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def assign2 (r : Row) : Input 8 := ![r.val.testBit 2,r.val.testBit 0,false,r.val.testBit 3,r.val.testBit 1,false,false,r.val.testBit 4]
theorem start2 (f : Fn (Input 8)) (h : Base 8 f) : pool p357 (liftF assign2 f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · cases b
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign2 (K false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign2 (K true) r = val 4294967295 r)⟩
  · fin_cases i <;> cases s
    · exact ⟨4042322160,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 0 false) r = val 4042322160 r)⟩
    · exact ⟨252645135,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 0 true) r = val 252645135 r)⟩
    · exact ⟨2863311530,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 1 false) r = val 2863311530 r)⟩
    · exact ⟨1431655765,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 1 true) r = val 1431655765 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 2 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 2 true) r = val 4294967295 r)⟩
    · exact ⟨4278255360,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 3 false) r = val 4278255360 r)⟩
    · exact ⟨16711935,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 3 true) r = val 16711935 r)⟩
    · exact ⟨3435973836,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 4 false) r = val 3435973836 r)⟩
    · exact ⟨858993459,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 4 true) r = val 858993459 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 5 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 5 true) r = val 4294967295 r)⟩
    · exact ⟨0,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 6 false) r = val 0 r)⟩
    · exact ⟨4294967295,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 6 true) r = val 4294967295 r)⟩
    · exact ⟨4294901760,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 7 false) r = val 4294901760 r)⟩
    · exact ⟨65535,by decide,funext (by decide : ∀ r : Row, liftF assign2 (lit 7 true) r = val 65535 r)⟩
theorem bound2 (k : ℕ) (h : Build (Base 8) k state2) : 7 ≤ k := by
  have b := mapBuild assign2 h start2
  have e : liftF assign2 state2 = val 4294899912 := funext (by decide : ∀ r : Row, liftF assign2 state2 r = val 4294899912 r)
  rw [e] at b
  have low := r729 k (fromSame (by decide) (by decide : same 4294899912 67383) b)
  omega
def state3 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 5) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
theorem bound3 (k : ℕ) (h : Build (Base 8) k state3) : 8 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 5 false h (pick 0) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 5 false) state3 = state2 := funext (all8 _ (by decide))
  have := bound2 m (eq ▸ hb)
  omega
def state4 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
theorem bound4 (k : ℕ) (h : Build (Base 8) k state4) : 10 ≤ k := by
  obtain ⟨b,m,sm,hb⟩ := keepTwo 2 h (pick 32) (by decide) (pick 0) (pick 255) (by decide)
  cases b
  · have eq : liftF (put 2 false) state4 = state1 := funext (all8 _ (by decide))
    have := bound1 m (eq ▸ hb)
    omega
  · have eq : liftF (put 2 true) state4 = state3 := funext (all8 _ (by decide))
    have := bound3 m (eq ▸ hb)
    omega
def state5 (x : Input 8) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
theorem bound5 (k : ℕ) (h : Build (Base 8) k state5) : 11 ≤ k := by
  obtain ⟨m,sm,hb⟩ := keepOne 6 false h (pick 1) (by decide) (pick 0) (pick 255) (by decide)
  have eq : liftF (put 6 false) state5 = state4 := funext (all8 _ (by decide))
  have := bound4 m (eq ▸ hb)
  omega
def target (x : Input 8) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem targetEq : target = state5 := funext (all8 _ (by decide))
def witness : List Gate := [⟨.or,[6,7]⟩, ⟨.or,[3,4]⟩, ⟨.or,[2,3]⟩, ⟨.or,[0,1]⟩, ⟨.or,[4,8]⟩, ⟨.or,[0,8]⟩, ⟨.or,[0,10]⟩, ⟨.and,[11,12]⟩, ⟨.and,[9,13]⟩, ⟨.and,[14,5]⟩, ⟨.or,[15,16]⟩, ⟨.or,[18,17]⟩]
theorem ok : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩
theorem outputs : ∀ x : Input 8, Circuit.eval ⟨witness,19⟩ (List.ofFn x) = state5 x := all8 _ (by decide)
end PEqualNP.Outside.L_meta_120936
open PEqualNP.Outside.L_meta_120936 PEqualNP.Outside.L_meta_120936.FreeGateCircuit in
theorem PEqualNP.Outside.L_meta_120936 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hg _ he
  by_cases hasNot : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨k,hk,hb⟩ := root 8 gs o hg
    have eq : (fun x : Fin 8 → Bool => PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs,o⟩ (List.ofFn x)) = state5 :=
      funext (fun x => (he x).trans (congrFun targetEq x))
    have low := bound5 k (eq ▸ hb)
    have := cnt_lt hasNot
    exact ⟨witness,19,ok,by change 12 ≤ gs.length; omega,fun x => (outputs x).trans (congrFun targetEq.symm x)⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g h
    obtain ⟨op,ar⟩ := hg g h
    rcases op with a | b | c
    · exact ⟨Or.inl a,ar⟩
    · exact ⟨Or.inr b,ar⟩
    · exact (hasNot ⟨g,h,c⟩).elim
