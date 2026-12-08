-- Prove2me | Theorems.hex_f3.hex_48.Thm_GlobalTheory_LocGrp_mem_of_gen
-- name    : GlobalTheory.LocGrp.mem_of_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:32.589458+00:00
-- url     : https://prove2.me/theorems/f34837ff-9bc4-5214-9b31-c206ef67226e
-- title:
--   Loc Grp: mem of gen
-- statement:
--   The Loc Grp construction uses the mem of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L294-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L294-L306

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem GlobalTheory.LocGrp.mem_of_gen {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] {c a : ℕ} (F : Frame k S.rank (n ⊕ Fin c))
    (H : Subgroup (GA D S)) (h1 : ∀ g₀ : GL n k, ∃ g ∈ H, p.IsLoc F g (embX c g₀))
    (h2 : ∀ g q, InN a q → p.IsLoc F g q → g ∈ H) {g : GA D S} {q : GL (n ⊕ Fin c) k} (hq : q ∈ R k n c a)
    (hg : p.IsLoc F g q) : g ∈ H := by sorry
