-- Prove2me | Theorems.hex_f9.hex_b3.Thm_P2M_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d__494b09a3a0dd
-- name    : P2M_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d__494b09a3a0dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:40.46399+00:00
-- url     : https://prove2.me/theorems/f9b36c3c-820f-502c-87c5-393b0c0acf76
-- title:
--   P2 M Lateral Theory Etale Foundations Chains Basic Pf chains d  494b09a3a0dd: P2 M Lateral Theory Etale Foundations Chains Basic Pf chains d  494b09a3a0dd
-- statement:
--   The P2 M Lateral Theory Etale Foundations Chains Basic Pf chains d  494b09a3a0dd construction uses the P2 M Lateral Theory Etale Foundations Chains Basic Pf chains d  494b09a3a0dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L23-L28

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

theorem P2M_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d__494b09a3a0dd (E : Spc) (p : ℕ) :
    (chainsXIso R E (p + 1)).inv ≫ ((chains R).obj E).d (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) ≫ (chainsXIso R E p).hom =
      ((chainsN R).obj E).d (p + 1) p := by sorry

alias «LateralTheory».«EtaleFoundations».«ChainsBasicPf».«chains_d'» := P2M_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d__494b09a3a0dd
