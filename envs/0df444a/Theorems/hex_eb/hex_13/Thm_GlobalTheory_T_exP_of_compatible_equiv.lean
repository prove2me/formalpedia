-- Prove2me | Theorems.hex_eb.hex_13.Thm_GlobalTheory_T_exP_of_compatible_equiv
-- name    : GlobalTheory.T.exP_of_compatible_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:01:06.836918+00:00
-- url     : https://prove2.me/theorems/eb132f98-6bd7-4054-bda6-dd79d97f6609
-- title:
--   T: ex P of compatible equiv
-- statement:
--   The T construction uses the ex P of compatible equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExPOfCompatibleEquivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExPOfCompatibleEquivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquiv
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_c6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exP_of_compatible_equiv : ∀ {ι : Type} [DecidableEq ι] (M N : Finset ι → Type) [∀ S, AddCommGroup (M S)] [∀ S, AddCommGroup (N S)] (r : ∀ {S T : Finset ι}, S ⊆ T → M S → M T) (r' : ∀ {S T : Finset ι}, S ⊆ T → N S → N T) (e : ∀ S, M S ≃+ N S), (∀ {S T : Finset ι} (h : S ⊆ T) x, e T (r h x) = r' h (e S x)) → ExP M r → ExP N r' := by sorry
