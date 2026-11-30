-- Prove2me | Theorems.hex_e1.hex_9c.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d
-- name    : LateralTheory.EtaleFoundations.ChainsBasicPf.chains_d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:51.948985+00:00
-- url     : https://prove2.me/theorems/e19c7c57-d85c-53a4-b094-7fe0f3eb9434
-- title:
--   Chains Basic Pf: chains d
-- statement:
--   The Chains Basic Pf construction uses the chains d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L18-L21

import Definitions.hex_f2.hex_29.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsFreeDescription
import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ChainsBasicPf
variable (R : Type) [CommRing R]

theorem LateralTheory.EtaleFoundations.ChainsBasicPf.chains_d (E : Spc) (p : ℕ) :
    ((chains R).obj E).d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) =
      (chainsXIso R E (p + 1)).hom ≫ ((chainsN R).obj E).d (p + 1) p ≫ (chainsXIso R E p).inv := by sorry
