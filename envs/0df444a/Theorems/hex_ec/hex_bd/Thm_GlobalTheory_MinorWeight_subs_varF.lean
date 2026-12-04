-- Prove2me | Theorems.hex_ec.hex_bd.Thm_GlobalTheory_MinorWeight_subs_varF
-- name    : GlobalTheory.MinorWeight.subs_varF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:15:36.539221+00:00
-- url     : https://prove2.me/theorems/ecbd2f9d-c58c-58f3-aa23-28576b798264
-- title:
--   Minor Weight: subs var F
-- statement:
--   The Minor Weight construction uses the subs var F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L102-L106

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.MinorWeight.subs_varF (c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (τ : D.what₂.Tau) (i : Fin m) (j : ℕ) :
    subs c (varF τ i j : MvPolynomial (FVar D m n) ℂ) = ∑ b : Fin m, varF τ b j * MvPolynomial.C (c τ b i) := by sorry
