-- Prove2me | Theorems.hex_eb.hex_81.Thm_GlobalTheory_LocMod_TransLaw_pairVal_dual
-- name    : GlobalTheory.LocMod.TransLaw.pairVal_dual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:20.296765+00:00
-- url     : https://prove2.me/theorems/eb81707a-f5c4-5c5c-8bd3-23cb1e942301
-- title:
--   Trans Law: pair Val dual
-- statement:
--   The Trans Law construction uses the pair Val dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L351-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L351-L358

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ : ℕ} (B : BesLev D σ)
variable {B} {s : k} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} {FA : Frame k B.A.rank n}
  {FV : Frame k B.V.rank (n ⊕ Fin c)}

theorem GlobalTheory.LocMod.TransLaw.pairVal_dual (h : p.IsBesFrame B s FA FV) (l : Fin c) (i : Fin (σ + 1)) (hl : σ < l.val)
    (hli : l.val + i.val = 2 * σ) : pairVal p FV (lastMat B.d (vecB B.o B.ζ)) (Sum.inr l) i =
      s * (-p.hz B / p.xi) * (-1 / p.xi) ^ (σ - 1 - i.val) := by sorry
