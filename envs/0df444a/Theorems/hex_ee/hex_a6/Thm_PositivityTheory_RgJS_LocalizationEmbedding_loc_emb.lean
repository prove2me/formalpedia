-- Prove2me | Theorems.hex_ee.hex_a6.Thm_PositivityTheory_RgJS_LocalizationEmbedding_loc_emb
-- name    : PositivityTheory.RgJS.LocalizationEmbedding.loc_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:08.853886+00:00
-- url     : https://prove2.me/theorems/eea64933-bc03-5689-8fc4-aa57be087852
-- title:
--   Localization Embedding: loc emb
-- statement:
--   The Localization Embedding construction uses the loc emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L104-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/PaddingMonotonicity/CauchyLocalOfCauchy.lean#L104-L114

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding

theorem PositivityTheory.RgJS.LocalizationEmbedding.loc_emb (hS : SchurJT) {m k q : ℕ} (α : Fin m → ℂˣ) (β : Fin k → ℂˣ) (s : ℂ)
    (l : {l : Fin k → ℕ // Antitone l}) :
    loc q α β s (emb l) = evalAt α (schur fun i => (padN m l.1 i : ℤ)) *
      evalAt (fun j => cU (β j)) (schur fun j => (l.1 j : ℤ)) * ((q : ℂ) ^ (-s)) ^ (∑ j, l.1 j) := by sorry
