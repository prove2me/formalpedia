-- Prove2me | Theorems.hex_fb.hex_e8.Thm_GlobalTheory_DefiniteCartan_eq_one_of_hasSig
-- name    : GlobalTheory.DefiniteCartan.eq_one_of_hasSig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:30:11.986689+00:00
-- url     : https://prove2.me/theorems/fbe83662-67d7-5715-ac14-070604e0483f
-- title:
--   Definite Cartan: eq one of has Sig
-- statement:
--   The Definite Cartan construction uses the eq one of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCompactArchimedeanMaximal.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteCompactArchimedeanMaximal.lean#L46-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIff
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.DefiniteCartan
open Matrix

theorem GlobalTheory.DefiniteCartan.eq_one_of_hasSig {n r : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (hM : HasSig M r 0) (hθ : IsCartan M θ) :
    θ = 1 := by sorry
