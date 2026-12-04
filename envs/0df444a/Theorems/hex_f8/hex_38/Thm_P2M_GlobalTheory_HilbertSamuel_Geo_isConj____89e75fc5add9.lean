-- Prove2me | Theorems.hex_f8.hex_38.Thm_P2M_GlobalTheory_HilbertSamuel_Geo_isConj____89e75fc5add9
-- name    : P2M_GlobalTheory_HilbertSamuel_Geo_isConj____89e75fc5add9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:29.531779+00:00
-- url     : https://prove2.me/theorems/f838bdb3-72e1-5cca-ba17-8a8cc2b97dbd
-- title:
--   P2 M Global Theory Hilbert Samuel Geo is Conj    89e75fc5add9: P2 M Global Theory Hilbert Samuel Geo is Conj    89e75fc5add9
-- statement:
--   The P2 M Global Theory Hilbert Samuel Geo is Conj    89e75fc5add9 construction uses the P2 M Global Theory Hilbert Samuel Geo is Conj    89e75fc5add9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean#L81-L82

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ComplexConjugate
open GlobalTheory
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Geo
variable (G : Geo F)

theorem P2M_GlobalTheory_HilbertSamuel_Geo_isConj____89e75fc5add9 (σ : F →+* ℂ) : (G.φ₂ σ).IsConj (G.φ₂ (ComplexEmbedding.conjugate σ)) := by sorry

alias «GlobalTheory».«HilbertSamuel».«Geo».«isConj_φ₂» := P2M_GlobalTheory_HilbertSamuel_Geo_isConj____89e75fc5add9
