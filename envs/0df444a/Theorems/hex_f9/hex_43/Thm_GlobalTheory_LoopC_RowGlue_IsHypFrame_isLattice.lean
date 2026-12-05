-- Prove2me | Theorems.hex_f9.hex_43.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_isLattice
-- name    : GlobalTheory.LoopC.RowGlue.IsHypFrame.isLattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:56:46.8002+00:00
-- url     : https://prove2.me/theorems/f943feae-c599-55d8-8f06-a60ca1b3b26d
-- title:
--   Is Hyp Frame: is Lattice
-- statement:
--   The Is Hyp Frame construction uses the is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L225-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L225-L234

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}

theorem GlobalTheory.LoopC.RowGlue.IsHypFrame.isLattice (H : IsHypFrame h e f) (hA : ∀ a, A a ≠ 0) (hB : ∀ a, B a ≠ 0) (hfg : L.FG)
    (hsp : ∀ w, Mid h e f w → w ∈ Submodule.span K (L : Set V)) :
    Submodule.IsLattice K (sumS A e ⊔ L ⊔ sumS B f) := by sorry
