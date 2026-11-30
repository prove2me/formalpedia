-- Prove2me | Theorems.hex_ee.hex_c4.Thm_DiscreteGroups_sglob_Stick_GSDatum_p_mem
-- name    : DiscreteGroups.sglob.Stick.GSDatum.p_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:21.619144+00:00
-- url     : https://prove2.me/theorems/eec4dc95-6a60-42b1-8142-0be981328272
-- title:
--   GSDatum: p mem
-- statement:
--   The GSDatum construction uses the p mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L56-L58

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
include D

theorem DiscreteGroups.sglob.Stick.GSDatum.p_mem : (p : A) ∈ Q.asIdeal := by sorry
