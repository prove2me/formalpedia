-- Prove2me | Theorems.hex_fc.hex_c0.Thm_GlobalTheory_CompanionTheory_Ggeo_finrank_kaehler_fractionRing_eq_of_basis
-- name    : GlobalTheory.CompanionTheory.Ggeo.finrank_kaehler_fractionRing_eq_of_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:26.474775+00:00
-- url     : https://prove2.me/theorems/fcc02668-be38-460e-9130-42a1082cf7bb
-- title:
--   Ggeo: finrank kaehler fraction Ring eq of basis
-- statement:
--   The Ggeo construction uses the finrank kaehler fraction Ring eq of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerFinrankFractionField.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KaehlerFinrankFractionField.lean#L7-L32

import Mathlib
import Definitions.hex_5c.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerFinrankFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.finrank_kaehler_fractionRing_eq_of_basis
    (S T K L : Type) [CommRing S] [CommRing T] [Field K] [Field L] [Algebra S T] [Algebra S K]
    [Algebra S L] [Algebra T L] [Algebra K L] [IsScalarTower S T L] [IsScalarTower S K L]
    [IsFractionRing S K] [IsFractionRing T L] (m : ℕ) (w : Fin m → T)
    (hli : LinearIndependent T (fun i => KaehlerDifferential.D S T (w i)))
    (hspan : Submodule.span T (Set.range fun i => KaehlerDifferential.D S T (w i)) = ⊤) :
    Module.finrank L (KaehlerDifferential K L) = m := by sorry
