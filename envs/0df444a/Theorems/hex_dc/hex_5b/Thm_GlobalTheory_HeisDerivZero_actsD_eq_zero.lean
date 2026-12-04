-- Prove2me | Theorems.hex_dc.hex_5b.Thm_GlobalTheory_HeisDerivZero_actsD_eq_zero
-- name    : GlobalTheory.HeisDerivZero.actsD_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:26:09.931588+00:00
-- url     : https://prove2.me/theorems/dc5b5325-b85a-5aa0-9a5a-3b5b401c9fdf
-- title:
--   Heis Deriv Zero: acts D eq zero
-- statement:
--   The Heis Deriv Zero construction uses the acts D eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergDerivativeZeroOrEmptyEqZero.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergDerivativeZeroOrEmptyEqZero.lean#L12-L37

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_b7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeZeroOrEmptyEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
open GlobalTheory GlobalTheory.HeisDerivZero

theorem GlobalTheory.HeisDerivZero.actsD_eq_zero {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ)
    (g h : SInf F (Fin n × Fin d)) (u : Matrix (Fin n) (Fin d) (AE F E))
    (hA : ActsD (evI F) (M.heisLine ψ u) g h) (hc : g = 0 ∨ IsEmpty (Fin n × Fin d)) : h = 0 := by sorry
