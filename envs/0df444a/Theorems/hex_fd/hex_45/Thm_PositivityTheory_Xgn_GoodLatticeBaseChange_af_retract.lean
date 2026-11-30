-- Prove2me | Theorems.hex_fd.hex_45.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_af_retract
-- name    : PositivityTheory.Xgn.GoodLatticeBaseChange.af_retract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:40.176141+00:00
-- url     : https://prove2.me/theorems/fd4590b3-e6fa-51e6-9ca3-565596414174
-- title:
--   Good Lattice Base Change: af retract
-- statement:
--   The Good Lattice Base Change construction uses the af retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FirstLatticeBaseChange.lean#L61-L75

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
variable {F : Type} [Zero F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)

theorem PositivityTheory.Xgn.GoodLatticeBaseChange.af_retract [One F] (χ : F → Ω) (h0 : χ 0 = 0) (h1 : χ 1 = 1)
    (hS : Summand (D.l1 R p) (LinearMap.range (linMap n χ))) :
    ∃ π : ((Fin n → F) → Ω) →ₗ[Ω] (Fin n → Ω), (∀ w, π (linMap n χ w) = w) ∧
      ∀ v ∈ D.l1 R p, π v ∈ D.af R p χ := by sorry
