import GOT.PaperExamples

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# The paper's ECMA-262 example with `IsArray` as a separate function

Unlike `GOT.ECMA262Example`, `IsArray` is not inlined here.  It is a separate
function that returns completion records, and the caller (an excerpt of
`FlattenIntoArray`) performs the `?` step and reads the `Value` field.

```
FlattenIntoArray(element):                 IsArray(argument):
  0: r = IsArray(element)                    10: if (argument : Object) 11 else 12
  1: if (r : Abrupt) 2 else 3   -- `?`       11: if (argument : RevokedProxy) 14 else 15
  2: return r                                12: c = {Type: "normal", Value: false}
  3: shouldFlatten = r.Value                 13: return c
  4: if (shouldFlatten) 5 else 6             14: c = {Type: "throw", Value: "TypeError"}
  5: ... LengthOfArrayLike(element) ...      15: c = {Type: "normal", Value: true}
```

Labels 12, 14, and 15 all continue at the single return label 13.

The analysis result at label 13 gives the returned record a type guard with
two record target types: the abrupt completion `{Type: "throw"}` and
`Normal[true]`.  Each says that the parameter symbol is an Object.  The guard
is instantiated at the return (label 1).  The `?` step (label 1) refines the
type of `r` on its non-abrupt side.  The field lookup `r.Value` (label 3) looks
up the guard of `r` with `{Value: true} ⊓ ⌈r⌉`, which is below `Normal[true]`,
so it finds the `Normal[true]` entry (`normalTrue_key_found`), and the
refinement on `shouldFlatten` (label 5) uses it.  The caller never checks the
type of `element`.  No auxiliary target `{Value: true}` is needed.

Simplifications: the Array test is dropped (every non-revoked Object yields
`Normal[true]`), the Proxy test is a dynamic check of a `Revoked` field, and
the recursive call `IsArray(proxyTarget)` is dropped.
-/

namespace GOT.ECMA262ExampleFull

def objectTy : Ty := .record []

/-- `Normal[true]`: a normal completion record containing `true`. -/
def normalTrueTy : Ty :=
  .record [("Type", .lit (.str "normal")), ("Value", .lit (.bool true))]

/-- `Normal[false]`. -/
def normalFalseTy : Ty :=
  .record [("Type", .lit (.str "normal")), ("Value", .lit (.bool false))]

/-- The throw completion returned for a revoked Proxy. -/
def throwTy : Ty :=
  .record [("Type", .lit (.str "throw")), ("Value", .lit (.str "TypeError"))]

/-- An abrupt completion record (a guard target, and the type tested by `?`). -/
def abruptTy : Ty := .record [("Type", .lit (.str "throw"))]

/-- A revoked Proxy object. -/
def revokedTy : Ty := .record [("Revoked", .lit (.bool true))]

def retTy : Ty := .union (.union normalTrueTy normalFalseTy) throwTy

def isArrayFn : Func := { params := ["argument"], entry := 10 }

def normalTrueFields : List (Field × Expr) :=
  [("Type", .prim (.str "normal")), ("Value", .prim (.bool true))]

def normalFalseFields : List (Field × Expr) :=
  [("Type", .prim (.str "normal")), ("Value", .prim (.bool false))]

def throwFields : List (Field × Expr) :=
  [("Type", .prim (.str "throw")), ("Value", .prim (.str "TypeError"))]

def ecmaProgram : Program :=
  { func := fun l => if 10 ≤ l then some isArrayFn else none
    inst := fun l =>
      match l with
      | 0 => some (.call "r" (.fn isArrayFn) [.var "element"])
      | 1 => some (.branch (.typeCheck (.var "r") abruptTy) 2 3)
      | 2 => some (.ret (.var "r"))
      | 3 => some (.assign "shouldFlatten" (.fieldAcc (.var "r") "Value"))
      | 4 => some (.branch (.var "shouldFlatten") 5 6)
      | 10 => some (.branch (.typeCheck (.var "argument") objectTy) 11 12)
      | 11 => some (.branch (.typeCheck (.var "argument") revokedTy) 14 15)
      | 12 => some (.alloc "c" normalFalseFields)
      | 13 => some (.ret (.var "c"))
      | 14 => some (.alloc "c" throwFields)
      | 15 => some (.alloc "c" normalTrueFields)
      | _ => none
    next := fun l =>
      match l with
      | 0 => some 1
      | 3 => some 4
      | 12 => some 13
      | 14 => some 13
      | 15 => some 13
      | _ => none }

/-! ## Analysis result -/

def targets : TargetTys := [abruptTy, normalTrueTy]

def entryΓ : TypingResult :=
  { env := fun x =>
      if x = "element" then some ((.sym 0, topG) : AbsVal) else none
    ψ := .tt
    eff := botEff
    targets := targets }

noncomputable def calleeEntryΓ : TypingResult :=
  callEntry entryΓ [.var "element"] isArrayFn

noncomputable def calleeObjectΓ : TypingResult :=
  refineOp calleeEntryΓ (.typeCheck (.var "argument") objectTy) true

noncomputable def calleeNonObjectΓ : TypingResult :=
  refineOp calleeEntryΓ (.typeCheck (.var "argument") objectTy) false

noncomputable def calleeRevokedΓ : TypingResult :=
  refineOp calleeObjectΓ (.typeCheck (.var "argument") revokedTy) true

noncomputable def calleeArrayΓ : TypingResult :=
  refineOp calleeObjectΓ (.typeCheck (.var "argument") revokedTy) false

open Classical in
/-- The guard of the returned completion record at the join of the three paths:
if the record is abrupt or is `Normal[true]`, the argument is an Object. -/
noncomputable def retGuard : Guard := fun τ =>
  if τ = abruptTy ∨ τ = normalTrueTy then .symTy 0 objectTy else .tt

/-- The result at the return label of `IsArray` (the join of labels 12, 14,
and 15).  This is the only hand-written result. -/
noncomputable def calleeRetΓ : TypingResult :=
  { env := fun x =>
      if x = "argument" then some ((.sym 0, topG) : AbsVal)
      else if x = "c" then some ((.ty retTy, retGuard) : AbsVal)
      else none
    ψ := .tt
    eff := botEff
    targets := targets }

noncomputable def afterCallΓ : TypingResult :=
  match evalAbs calleeRetΓ (.var "c") with
  | some av =>
      let Γc := applyEff entryΓ calleeRetΓ.eff
      updateX Γc "r"
        (bindG (instantiate av entryΓ calleeRetΓ.eff [.var "element"]) Γc.ψ)
  | none => entryΓ

noncomputable def abruptΓ : TypingResult :=
  refineOp afterCallΓ (.typeCheck (.var "r") abruptTy) true

noncomputable def normalΓ : TypingResult :=
  refineOp afterCallΓ (.typeCheck (.var "r") abruptTy) false

/-- Not a label of the program: the result of testing `r : Normal[true]`
directly at label 1 (see `direct_upper_object`). -/
noncomputable def directΓ : TypingResult :=
  refineOp afterCallΓ (.typeCheck (.var "r") normalTrueTy) true

noncomputable def afterValueΓ : TypingResult :=
  match evalAbs normalΓ (.fieldAcc (.var "r") "Value") with
  | some av => updateX normalΓ "shouldFlatten" av
  | none => normalΓ

noncomputable def thenΓ : TypingResult :=
  refineOp afterValueΓ (.var "shouldFlatten") true

noncomputable def elseΓ : TypingResult :=
  refineOp afterValueΓ (.var "shouldFlatten") false

noncomputable def ecmaAnalysis : AnalysisResult :=
  { flow := fun l =>
      match l with
      | 0 => entryΓ
      | 1 => afterCallΓ
      | 2 => abruptΓ
      | 3 => normalΓ
      | 4 => afterValueΓ
      | 5 => thenΓ
      | 6 => elseΓ
      | 10 => calleeEntryΓ
      | 11 => calleeObjectΓ
      | 12 => calleeNonObjectΓ
      | 13 => calleeRetΓ
      | 14 => calleeRevokedΓ
      | 15 => calleeArrayΓ
      | _ => topTR targets
    callSites := fun entry lc => entry = 10 ∧ lc = 0 }

/-! ## Subtyping facts used to evaluate guard lookups

They are stated on the unfolded types because `simp` meets them in that form. -/

local notation "NT" =>
  Ty.record [("Type", Ty.lit (Prim.str "normal")), ("Value", Ty.lit (Prim.bool true))]
local notation "NF" =>
  Ty.record [("Type", Ty.lit (Prim.str "normal")), ("Value", Ty.lit (Prim.bool false))]
local notation "TH" =>
  Ty.record [("Type", Ty.lit (Prim.str "throw")), ("Value", Ty.lit (Prim.str "TypeError"))]
local notation "VT" => Ty.record [("Value", Ty.lit (Prim.bool true))]
local notation "AB" => Ty.record [("Type", Ty.lit (Prim.str "throw"))]
local notation "RT" => Ty.union (Ty.union NT NF) TH

theorem sub_refl (τ : Ty) : Subty τ τ := fun _ _ h => h

theorem nsub_tf : ¬ Subty (.lit (.bool true)) (.lit (.bool false)) := by
  intro h
  have := h (fun _ => none) (.prim (.bool true)) rfl
  simp [gammaTy] at this

theorem nsub_ft : ¬ Subty (.lit (.bool false)) (.lit (.bool true)) := by
  intro h
  have := h (fun _ => none) (.prim (.bool false)) rfl
  simp [gammaTy] at this

theorem nsub_lit_record (b : Bool) (fs : List (Field × Ty)) :
    ¬ Subty (.lit (.bool b)) (.record fs) := by
  intro h
  have := h (fun _ => none) (.prim (.bool b)) rfl
  simp [gammaTy] at this

/-- A heap whose only record is `Normal[true]`. -/
def normalTrueHeap : Heap := fun _ =>
  some fun f =>
    if f = "Type" then some (.prim (.str "normal"))
    else if f = "Value" then some (.prim (.bool true)) else none

/-- A heap whose only record is `Normal[false]`. -/
def normalFalseHeap : Heap := fun _ =>
  some fun f =>
    if f = "Type" then some (.prim (.str "normal"))
    else if f = "Value" then some (.prim (.bool false)) else none

/-- A heap whose only record is the throw completion. -/
def throwHeap : Heap := fun _ =>
  some fun f =>
    if f = "Type" then some (.prim (.str "throw"))
    else if f = "Value" then some (.prim (.str "TypeError")) else none

theorem nsub_normal_lit (b : Bool) : ¬ Subty (.diff RT AB) (.lit (.bool b)) := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem nsub_normal_ab : ¬ Subty (.diff RT AB) AB := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem ndisj_normal_nt : ¬ TyDisjoint (.diff RT AB) NT := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem nsub_abrupt_lit (b : Bool) : ¬ Subty (.inter RT AB) (.lit (.bool b)) := by
  intro h
  have := h throwHeap (.addr 0)
  simp [gammaTy, gammaFlds, throwHeap] at this

theorem sub_abrupt_ab : Subty (.inter RT AB) AB := fun _ _ h => h.2

theorem nsub_normal_nt : ¬ Subty (.diff RT AB) NT := by
  intro h
  have := h normalFalseHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalFalseHeap] at this

theorem nsub_abrupt_nt : ¬ Subty (.inter RT AB) NT := by
  intro h
  have := h throwHeap (.addr 0)
  simp [gammaTy, gammaFlds, throwHeap] at this

theorem nsub_direct_lit (b : Bool) : ¬ Subty (.inter RT NT) (.lit (.bool b)) := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem nsub_direct_ab : ¬ Subty (.inter RT NT) AB := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem sub_direct_nt : Subty (.inter RT NT) NT := fun _ _ h => h.2

/-! The key of the field lookup `r.Value` on the non-abrupt side of `?`:
`{Value: true} ⊓ ⌈r⌉`, where `⌈r⌉ = RT ⊓ (RT \ AB)` is the type of `r` refined
by the negative type check. -/

local notation "KT" => Ty.inter VT (Ty.inter RT (Ty.diff RT AB))

theorem nsub_key_lit (b : Bool) : ¬ Subty KT (.lit (.bool b)) := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

theorem nsub_key_ab : ¬ Subty KT AB := by
  intro h
  have := h normalTrueHeap (.addr 0)
  simp [gammaTy, gammaFlds, normalTrueHeap] at this

/-- `Normal[true]` is above `{Value: true} ⊓ ⌈r⌉`: among the completion records
that `IsArray` returns, only `Normal[true]` has a `true` value. -/
theorem sub_key_nt : Subty KT NT := by
  intro h v hv
  simp only [gammaTy, gammaFlds] at hv ⊢
  obtain ⟨⟨a, r, rfl, hr, ⟨w, hw, rfl⟩, _⟩, hrt, _⟩ := hv
  rcases hrt with (⟨a', r', ha', hr', h1, h2, _⟩ |
    ⟨a', r', ha', hr', h1, ⟨w2, hw2, hw2'⟩, _⟩) |
    ⟨a', r', ha', hr', h1, ⟨w2, hw2, hw2'⟩, _⟩
  · exact ⟨a', r', ha', hr', h1, h2, trivial⟩
  · cases ha'; rw [hr] at hr'; cases hr'; rw [hw] at hw2; cases hw2; cases hw2'
  · cases ha'; rw [hr] at hr'; cases hr'; rw [hw] at hw2; cases hw2; cases hw2'

/-! ## What the abstract operations compute in the caller -/

open Lean.Parser.Tactic in
/-- Unfolds the abstract operations and decides the guard lookups. -/
macro "ecma_simp" loc:(location)? : tactic =>
  `(tactic| simp [thenΓ, abruptΓ, normalΓ, directΓ, refineOp, afterValueΓ, afterCallΓ, calleeRetΓ,
    evalAbs, bindG, applyEff, weakenTR, weakenEnv, entryΓ, fieldGuard, fieldGuardIn, checkGuard,
    checkDerive, guardRefine,
    updateX, updFn, instantiate, argPairs, argAbsVals, argAbsVal, argSymTy, weakenSym,
    transportAbsValGuard, symGuardInstantiate, psiInstantiate, symInstantiate, guardMeet,
    topG, weakenGuard, weakenDelta, weakenTy, weakenFlds, heapIndep, inferPsi, symDerive,
    weakenXGuard, weakenX, retGuard, abruptTy, retTy, normalTrueTy,
    normalFalseTy, throwTy, objectTy, botEff, targets, symRefine,
    tyTrue, tyFalse, guardLookup, analysisTargets, refineProp, refinePropAux,
    sub_refl, nsub_tf, nsub_ft, nsub_lit_record,
    nsub_normal_lit, nsub_normal_ab, ndisj_normal_nt,
    nsub_abrupt_lit, sub_abrupt_ab, nsub_normal_nt,
    nsub_abrupt_nt, nsub_direct_lit, nsub_direct_ab, sub_direct_nt,
    nsub_key_lit, nsub_key_ab, sub_key_nt,
    upperTy, symBound, gammaTy] $[$loc]?)

/-- The guard that guard instantiation gives `r` at the return (label 1). -/
theorem afterCall_r_guard :
    ∃ G, afterCallΓ.env "r" = some (.ty retTy, G) ∧
      G abruptTy = .and (.and .tt (.and (.symTy 0 objectTy) .tt)) .tt ∧
      G normalTrueTy = .and (.and .tt (.and (.symTy 0 objectTy) .tt)) .tt := by
  ecma_simp

/-- The non-abrupt side of `?` (label 3) refines the type of `r` by the
negative type check: `⌈r⌉ = RT ⊓ (RT \ AB)`. -/
theorem normal_r_type :
    ∃ G, normalΓ.env "r" = some (.ty (.inter retTy (.diff retTy abruptTy)), G) := by
  ecma_simp

/-- The guard that the field lookup `r.Value` gives `shouldFlatten` (label 4):
its `#t` entry carries the `Normal[true]` entry of the guard of `r`, which says
that the symbol of `element` is an Object.  (The other conjuncts are the path
condition `r : RT \ AB`.) -/
theorem afterValue_shouldFlatten_guard :
    (afterValueΓ.env "shouldFlatten").map (fun av => av.2 tyTrue) =
      some (.and
        (.and
          (.and
            (.and (.and .tt (.and (.symTy 0 objectTy) .tt)) .tt)
            (.and (.and .tt (.varTy "r" (.diff retTy abruptTy))) .tt))
          .tt)
        (.and (.and .tt (.varTy "r" (.diff retTy abruptTy))) .tt)) := by
  ecma_simp

/-- In the result of the then branch (label 5), the symbol of `element` is
bounded by Object. -/
theorem then_upper_object : Subty (upperTy thenΓ.ψ (.sym 0)) objectTy := by
  intro h v hv
  ecma_simp at hv
  rcases hv with ⟨a, rfl, r, hr, hf⟩
  simp only [objectTy, gammaTy]
  exact ⟨a, r, rfl, hr, hf⟩

theorem then_element_entry : ∃ G, thenΓ.env "element" = some (.sym 0, G) := by
  ecma_simp

/-- In the result of the abrupt side of `?` (label 2), the symbol of `element`
is bounded by Object as well. -/
theorem abrupt_upper_object : Subty (upperTy abruptΓ.ψ (.sym 0)) objectTy := by
  intro h v hv
  ecma_simp at hv
  rcases hv with ⟨a, rfl, r, hr, hf⟩
  simp only [objectTy, gammaTy]
  exact ⟨a, r, rfl, hr, hf⟩

/-- The guard entry keyed on `Normal[true]` is usable too, but only by a
dynamic type check of `r` itself: `if (r : Normal[true])` right after the call
bounds the symbol of `element` by Object. -/
theorem direct_upper_object : Subty (upperTy directΓ.ψ (.sym 0)) objectTy := by
  intro h v hv
  ecma_simp at hv
  rcases hv with ⟨a, rfl, r, hr, hf⟩
  simp only [objectTy, gammaTy]
  exact ⟨a, r, rfl, hr, hf⟩

/-! ## The callee: facts about its paths and the join at the return -/

theorem calleeEntry_eq :
    calleeEntryΓ =
      { env := fun x =>
          if x = "argument" then some ((.sym 0, topG) : AbsVal) else none
        ψ := .and (.symTy 0 .top) .tt
        eff := botEff
        targets := targets } := by
  simp [calleeEntryΓ, callEntry, isArrayFn, callEntryPsi, entryΓ, evalAbs, bindG,
    upperTy, symBound, List.range, List.range.loop]
  funext x
  by_cases h : x = "argument"
  · subst h; simp
  · have h' : ¬ "argument" = x := fun e => h e.symm
    simp [h, h']

open Lean.Parser.Tactic in
/-- Unfolds the results of the callee's branches. -/
macro "callee_simp" loc:(location)? : tactic =>
  `(tactic| simp [calleeArrayΓ, calleeRevokedΓ, calleeObjectΓ, calleeNonObjectΓ,
    calleeEntry_eq, refineOp, evalAbs, bindG, checkGuard, inferPsi,
    symDerive, guardLookup, analysisTargets, tyTrue, tyFalse, refineProp, refinePropAux,
    sub_refl, nsub_tf, nsub_ft, nsub_lit_record, targets, abruptTy,
    normalTrueTy, weakenX,
    upperTy, symBound, SatProp, gammaTy] $[$loc]?)

theorem calleeNonObject_env (x : Var) :
    calleeNonObjectΓ.env x =
      if x = "argument" then some ((.sym 0, topG) : AbsVal) else none := by
  callee_simp

theorem calleeRevoked_env (x : Var) :
    calleeRevokedΓ.env x =
      if x = "argument" then some ((.sym 0, topG) : AbsVal) else none := by
  callee_simp

theorem calleeArray_env (x : Var) :
    calleeArrayΓ.env x =
      if x = "argument" then some ((.sym 0, topG) : AbsVal) else none := by
  callee_simp

theorem calleeNonObject_eff : calleeNonObjectΓ.eff = botEff := by callee_simp
theorem calleeRevoked_eff : calleeRevokedΓ.eff = botEff := by callee_simp
theorem calleeArray_eff : calleeArrayΓ.eff = botEff := by callee_simp

theorem calleeRevoked_psi (η : SymValuation) (h : Heap) (ρ : Env)
    (hψ : SatProp η h ρ (weakenX "c" calleeRevokedΓ.ψ)) : gammaTy objectTy h (η 0) := by
  callee_simp at hψ
  exact hψ.2

theorem calleeArray_psi (η : SymValuation) (h : Heap) (ρ : Env)
    (hψ : SatProp η h ρ (weakenX "c" calleeArrayΓ.ψ)) : gammaTy objectTy h (η 0) := by
  callee_simp at hψ
  exact hψ.2

theorem alloc_symTy (Γ : TypingResult) (p q : Prim) (av : AbsVal)
    (hav : allocAbs Γ [("Type", .prim p), ("Value", .prim q)] = some av) :
    av.1 = .record [("Type", .ty (.lit p)), ("Value", .ty (.lit q))] := by
  simp [allocAbs, evalAbs, bindG] at hav
  rw [← hav]

/-- The value of an allocated completion record has the record type of its
two literal fields. -/
theorem alloc_value_ty (Γ : TypingResult) (p q : Prim) (av : AbsVal)
    (hav : allocAbs Γ [("Type", .prim p), ("Value", .prim q)] = some av)
    (η : SymValuation) (h : Heap) (v : Value) (hv : ValDenote η h av.1 v) :
    gammaTy (.record [("Type", .lit p), ("Value", .lit q)]) h v := by
  rw [alloc_symTy Γ p q av hav] at hv
  have hty := upperTy_sound η h (fun _ => none) .tt _ v hv trivial
  simpa only [upperTy, upperFlds] using hty

/-- The join at the return label of `IsArray`: a result whose `c` is described
by `av` is below `calleeRetΓ` when every value of `av` is a completion record
and, if it belongs to one of the two guard targets, the argument is an
Object. -/
theorem join_le (Γ : TypingResult) (av : AbsVal)
    (henv : ∀ x, Γ.env x =
      if x = "argument" then some ((.sym 0, topG) : AbsVal) else none)
    (heff : Γ.eff = botEff)
    (hval : ∀ η h ρ v, ValDenote η h av.1 v → SatProp η h ρ (weakenX "c" Γ.ψ) →
      gammaTy retTy h v ∧
      (gammaTy abruptTy h v ∨ gammaTy normalTrueTy h v →
        gammaTy objectTy h (η 0))) :
    leTR (updateX Γ "c" av) calleeRetΓ := by
  intro η h₀ m hΓ
  rcases hΓ with ⟨henvOK, hψ, hevo⟩
  refine ⟨?_, trivial, ?_⟩
  · intro x v hx
    rcases henvOK x v hx with ⟨av', hav', hok⟩
    by_cases hc : x = "c"
    · subst hc
      simp [updateX, updFn] at hav'
      subst hav'
      have hv := hval η m.heap m.env v hok.1 hψ
      refine ⟨((.ty retTy, retGuard) : AbsVal), by simp [calleeRetΓ], .ty hv.1, ?_⟩
      intro τT hτ
      simp only [retGuard]
      split
      · next heq =>
          rcases heq with heq | heq
          · subst heq
            exact hv.2 (Or.inl hτ)
          · subst heq
            exact hv.2 (Or.inr hτ)
      · trivial
    · by_cases ha : x = "argument"
      · subst ha
        simp [updateX, updFn, henv] at hav'
        subst hav'
        exact ⟨((.sym 0, topG) : AbsVal), by simp [calleeRetΓ], hok.1, fun _ _ => trivial⟩
      · simp [updateX, updFn, henv, hc, ha] at hav'
  · have : (updateX Γ "c" av).eff = botEff := heff
    rw [this] at hevo
    exact hevo

/-- Label 15: `Normal[true]` is returned only for an Object (path condition). -/
theorem calleeArray_join (av : AbsVal)
    (hav : allocAbs calleeArrayΓ normalTrueFields = some av) :
    leTR (updateX calleeArrayΓ "c" av) calleeRetΓ := by
  apply join_le calleeArrayΓ av calleeArray_env calleeArray_eff
  intro η h ρ v hv hψ
  exact ⟨Or.inl (Or.inl (alloc_value_ty _ _ _ av hav η h v hv)),
    fun _ => calleeArray_psi η h ρ hψ⟩

/-- Label 14: the throw completion is returned only for an Object (path
condition). -/
theorem calleeRevoked_join (av : AbsVal)
    (hav : allocAbs calleeRevokedΓ throwFields = some av) :
    leTR (updateX calleeRevokedΓ "c" av) calleeRetΓ := by
  apply join_le calleeRevokedΓ av calleeRevoked_env calleeRevoked_eff
  intro η h ρ v hv hψ
  exact ⟨Or.inr (alloc_value_ty _ _ _ av hav η h v hv),
    fun _ => calleeRevoked_psi η h ρ hψ⟩

/-- Label 12: `Normal[false]` is neither abrupt nor `Normal[true]`, so all
guard entries hold vacuously. -/
theorem calleeNonObject_join (av : AbsVal)
    (hav : allocAbs calleeNonObjectΓ normalFalseFields = some av) :
    leTR (updateX calleeNonObjectΓ "c" av) calleeRetΓ := by
  apply join_le calleeNonObjectΓ av calleeNonObject_env calleeNonObject_eff
  intro η h ρ v hv hψ
  have hty := alloc_value_ty _ _ _ av hav η h v hv
  refine ⟨Or.inl (Or.inr hty), ?_⟩
  intro hkey
  exfalso
  simp [abruptTy, normalTrueTy, gammaTy, gammaFlds] at hty hkey
  rcases hty with ⟨a, rfl, r, hr, hnormal, hfalse⟩
  rcases hkey with ⟨a', ha', r', hr', hab⟩ |
    ⟨a', ha', r', hr', _, hvt⟩
  · cases ha'
    rw [hr] at hr'
    cases hr'
    rw [hnormal] at hab
    simp at hab
  · cases ha'
    rw [hr] at hr'
    cases hr'
    rw [hfalse] at hvt
    cases hvt

/-! ## Well-formedness and validity -/

theorem ecmaProgram_wf : WFProgram ecmaProgram := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l l' hn
    simp only [ecmaProgram] at hn ⊢
    split at hn <;> simp at hn <;> subst hn <;> simp
  · intro l e lt lf hi
    simp only [ecmaProgram] at hi ⊢
    split at hi <;> simp at hi <;> rcases hi with ⟨_, rfl, rfl⟩ <;> simp
  · intro l Λ hΛ
    simp only [ecmaProgram] at hΛ ⊢
    split at hΛ <;> simp at hΛ
    subst hΛ
    simp [isArrayFn]
  · intro l i hi Λ hΛ
    simp only [ecmaProgram] at hi ⊢
    split at hi <;> simp at hi <;> subst hi <;>
      simp [instFns, exprFns, normalTrueFields, normalFalseFields, throwFields] at hΛ
    subst hΛ
    simp [isArrayFn]
  · intro l x fes hi
    simp only [ecmaProgram] at hi
    split at hi <;> simp at hi <;> rcases hi with ⟨_, rfl⟩ <;>
      simp [normalTrueFields, normalFalseFields, throwFields]

theorem leTR_refl (Γ : TypingResult) : leTR Γ Γ := fun _ _ _ h => h

theorem ecmaAnalysis_valid : ValidAnalysis ecmaProgram ecmaAnalysis := by
  intro l i hi
  simp only [ecmaProgram] at hi
  split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi <;> subst hi
  · -- label 0: the call to `IsArray`
    intro Λ hcall
    rcases hcall with ⟨_, η, h₀, m, _, _, hev⟩
    simp only [evalExpr, Option.some.injEq, Value.funcVal.injEq] at hev
    subst hev
    exact ⟨⟨rfl, rfl⟩, leTR_refl _⟩
  · -- label 1: the `?` step
    exact ⟨leTR_refl _, leTR_refl _⟩
  · -- label 2: the return of the abrupt completion (no call site)
    intro Λ hΛ
    simp [ecmaProgram] at hΛ
  · -- label 3: `shouldFlatten = r.Value`
    intro l' hn av hav
    simp [ecmaProgram] at hn
    subst hn
    change leTR (updateX normalΓ "shouldFlatten" av) afterValueΓ
    have hav' : evalAbs normalΓ (.fieldAcc (.var "r") "Value") = some av := hav
    unfold afterValueΓ
    rw [hav']
    exact leTR_refl _
  · -- label 4: the branch on `shouldFlatten`
    exact ⟨leTR_refl _, leTR_refl _⟩
  · -- label 10: the Object check of `IsArray`
    exact ⟨leTR_refl _, leTR_refl _⟩
  · -- label 11: the revoked Proxy check of `IsArray`
    exact ⟨leTR_refl _, leTR_refl _⟩
  · -- label 12: allocation of `Normal[false]`
    intro l' hn av hav
    simp [ecmaProgram] at hn
    subst hn
    exact calleeNonObject_join av hav
  · -- label 13: the return of `IsArray`
    intro Λ hΛ lc x e₀ args lc' hsite hcall hn av hav
    rcases hsite with ⟨_, rfl⟩
    simp [ecmaProgram] at hcall hn
    rcases hcall with ⟨rfl, rfl, rfl⟩
    subst hn
    change leTR
      (updateX (applyEff entryΓ calleeRetΓ.eff) "r"
        (bindG (instantiate av entryΓ calleeRetΓ.eff [.var "element"])
          (applyEff entryΓ calleeRetΓ.eff).ψ)) afterCallΓ
    have hav' : evalAbs calleeRetΓ (.var "c") = some av := hav
    unfold afterCallΓ
    rw [hav']
    exact leTR_refl _
  · -- label 14: allocation of the throw completion
    intro l' hn av hav
    simp [ecmaProgram] at hn
    subst hn
    exact calleeRevoked_join av hav
  · -- label 15: allocation of `Normal[true]`
    intro l' hn av hav
    simp [ecmaProgram] at hn
    subst hn
    exact calleeArray_join av hav

/-! ## A concrete run that reaches the then branch -/

def emptyRecord : Record := fun _ => none

def initialHeap : Heap := fun a =>
  if a = 0 then some emptyRecord else none

def initialEnv : Env := fun x =>
  if x = "element" then some (.addr 0) else none

def initialMemory : Memory := ⟨initialHeap, initialEnv⟩

def initialState : ConcState := .mk .eps 0 initialMemory

def exampleValuation : SymValuation := fun _ => .addr 0

theorem initial_covers :
    Covers ecmaProgram ecmaAnalysis initialHeap initialState := by
  simp only [initialState, Covers]
  constructor
  · constructor
    · intro x v hx
      simp [initialMemory, initialEnv] at hx
      rcases hx with ⟨rfl, rfl⟩
      simp [initialMemory, WFValue, initialHeap]
    · intro a r f v ha hv
      simp [initialMemory, initialHeap] at ha
      rcases ha with ⟨rfl, rfl⟩
      simp [emptyRecord] at hv
  refine ⟨⟨exampleValuation, ?_, trivial, ?_⟩, trivial, trivial⟩
  · intro k
    simp [exampleValuation, initialMemory, WFValue, initialHeap]
  · constructor
    · intro x v hx
      simp [initialMemory, initialEnv] at hx
      rcases hx with ⟨rfl, rfl⟩
      refine ⟨((.sym 0, topG) : AbsVal), ?_, ?_, ?_⟩
      · simp [ecmaAnalysis, entryΓ]
      · exact .sym 0
      · intro τ hτ
        trivial
    · exact ⟨trivial, heapEvolves_refl botEff initialHeap⟩

def callerFrame : CallCtx := .frame (.mk .eps 0 initialMemory)

def calleeEnv : Env := bindParams ["argument"] [.addr 0]

def calleeMemory : Memory := ⟨initialHeap, calleeEnv⟩

def completionValues : List (Field × Value) :=
  [("Type", .prim (.str "normal")), ("Value", .prim (.bool true))]

def allocHeap : Heap :=
  updFn initialHeap 1 (some (fun f => completionValues.lookup f))

def allocMemory : Memory :=
  ⟨allocHeap, updFn calleeEnv "c" (some (.addr 1))⟩

def afterCallMemory : Memory :=
  ⟨allocHeap, updFn initialEnv "r" (some (.addr 1))⟩

def afterValueMemory : Memory :=
  ⟨allocHeap,
    updFn (updFn initialEnv "r" (some (.addr 1))) "shouldFlatten"
      (some (.prim (.bool true)))⟩

def calleeEntryState : ConcState := .mk callerFrame 10 calleeMemory
def calleeObjectState : ConcState := .mk callerFrame 11 calleeMemory
def calleeArrayState : ConcState := .mk callerFrame 15 calleeMemory
def calleeRetState : ConcState := .mk callerFrame 13 allocMemory
def afterCallState : ConcState := .mk .eps 1 afterCallMemory
def normalState : ConcState := .mk .eps 3 afterCallMemory
def afterValueState : ConcState := .mk .eps 4 afterValueMemory
def thenState : ConcState := .mk .eps 5 afterValueMemory

theorem step_call : Step ecmaProgram initialState calleeEntryState := by
  apply Step.call (x := "r") (e₀ := .fn isArrayFn) (args := [.var "element"])
    (Λ := isArrayFn) (vs := [.addr 0])
  · rfl
  · rfl
  · rfl

theorem step_object : Step ecmaProgram calleeEntryState calleeObjectState := by
  apply Step.branchT (e := .typeCheck (.var "argument") objectTy) (lf := 12)
    (v := .prim (.bool true))
  · rfl
  · rfl
  · rfl

theorem step_not_revoked : Step ecmaProgram calleeObjectState calleeArrayState := by
  apply Step.branchF (e := .typeCheck (.var "argument") revokedTy) (lt := 14)
    (v := .prim (.bool false))
  · rfl
  · rfl
  · rfl

theorem step_alloc : Step ecmaProgram calleeArrayState calleeRetState := by
  apply Step.alloc (x := "c") (fes := normalTrueFields) (fvs := completionValues) (a := 1)
  · rfl
  · rfl
  · rfl
  · rfl

theorem step_ret : Step ecmaProgram calleeRetState afterCallState := by
  apply Step.ret (e := .var "c") (v := .addr 1) (x := "r") (e₀ := .fn isArrayFn)
    (args := [.var "element"])
  · rfl
  · rfl
  · rfl
  · rfl

theorem step_not_abrupt : Step ecmaProgram afterCallState normalState := by
  apply Step.branchF (e := .typeCheck (.var "r") abruptTy) (lt := 2)
    (v := .prim (.bool false))
  · rfl
  · rfl
  · rfl

theorem step_value : Step ecmaProgram normalState afterValueState := by
  apply Step.assign (x := "shouldFlatten") (e := .fieldAcc (.var "r") "Value")
    (v := .prim (.bool true))
  · rfl
  · rfl
  · rfl

theorem step_then : Step ecmaProgram afterValueState thenState := by
  apply Step.branchT (e := .var "shouldFlatten") (lf := 6) (v := .prim (.bool true))
  · rfl
  · rfl
  · rfl

theorem then_reachable : Reach ecmaProgram initialState thenState :=
  .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail .refl step_call) step_object)
    step_not_revoked) step_alloc) step_ret) step_not_abrupt) step_value) step_then

theorem then_state_covered :
    Covers ecmaProgram ecmaAnalysis initialHeap thenState :=
  soundness ecmaProgram ecmaAnalysis ecmaProgram_wf ecmaAnalysis_valid
    initialState initial_covers thenState then_reachable

/-- The Object type of `element` in the then branch, derived from the analysis
result `thenΓ` with `var_type_sound`. -/
theorem then_branch_element_is_object :
    gammaTy objectTy thenState.mem.heap (.addr 0) := by
  obtain ⟨G, hG⟩ := then_element_entry
  have h := var_type_sound ecmaProgram ecmaAnalysis ecmaProgram_wf ecmaAnalysis_valid
    initialState thenState initial_covers then_reachable "element" (.addr 0) (.sym 0, G)
    (by show updFn (updFn initialEnv "r" (some (.addr 1))) "shouldFlatten"
          (some (.prim (.bool true))) "element" = _
        simp [updFn, initialEnv])
    (by show thenΓ.env "element" = _; exact hG)
  exact then_upper_object _ _ h

theorem full_ecma_example_sound :
    Reach ecmaProgram initialState thenState ∧
    Covers ecmaProgram ecmaAnalysis initialHeap thenState ∧
    gammaTy objectTy thenState.mem.heap (.addr 0) :=
  ⟨then_reachable, then_state_covered, then_branch_element_is_object⟩

/-! ## Why the `Normal[true]` entry is found

The field lookup `shouldFlatten = r.Value` looks up the guard of `r` with
`{Value: true} ⊓ ⌈r⌉`.  The type `⌈r⌉` of `r` on the non-abrupt side of `?`
excludes the other records with a `true` value, so the key is below
`Normal[true]`.  Without `⌈r⌉`, the key `{Value: true}` is not below
`Normal[true]`, and the entry is lost. -/

theorem normalTrue_key_found (G : Guard) :
    fieldGuardIn [tyTrue, tyFalse, normalTrueTy] G "Value"
      (.inter retTy (.diff retTy abruptTy)) tyTrue = .and (G normalTrueTy) .tt := by
  simp [fieldGuardIn, guardLookup, tyTrue, tyFalse, normalTrueTy, retTy, normalFalseTy,
    throwTy, abruptTy, nsub_key_lit, sub_key_nt]

end GOT.ECMA262ExampleFull
