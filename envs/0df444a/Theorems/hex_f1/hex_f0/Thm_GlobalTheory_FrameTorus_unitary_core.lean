-- Prove2me | Theorems.hex_f1.hex_f0.Thm_GlobalTheory_FrameTorus_unitary_core
-- name    : GlobalTheory.FrameTorus.unitary_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:35.694259+00:00
-- url     : https://prove2.me/theorems/f1f0cc96-b2cc-5c37-ac8e-8bab0707b7b4
-- title:
--   Frame Torus: unitary core
-- statement:
--   The Frame Torus construction uses the unitary core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTorusElementExists.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTorusElementExists.lean#L39-L50

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreRest
import Definitions.hex_d8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagKey
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExists
import Theorems.hex_c5.hex_34.Thm_Formalism_L2_Pj_FJ_unitary_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.FrameTorus
open Matrix
variable {A : Type} [CommRing A] {n q : ℕ}

theorem GlobalTheory.FrameTorus.unitary_core (J : Matrix (Fin n) (Fin n) A) (X Xc Y Yc : Matrix (Fin n) (Fin q) A) (a b : Fin q → A)
    (h1 : Xᵀ * J * Xc = 0) (h2 : Xᵀ * J * Yc = 1) (h3 : Yᵀ * J * Xc = 1) (h4 : Yᵀ * J * Yc = 0)
    (hab : ∀ i, a i + b i + a i * b i = 0) :
    (1 + J * Yc * diagonal a * Xᵀ + J * Xc * diagonal b * Yᵀ) * J *
      (1 + Xc * diagonal a * (Yᵀ * J) + Yc * diagonal b * (Xᵀ * J)) = J := by sorry
