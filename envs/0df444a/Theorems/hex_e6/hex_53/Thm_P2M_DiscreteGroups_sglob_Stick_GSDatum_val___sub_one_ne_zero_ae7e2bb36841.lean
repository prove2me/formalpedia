-- Prove2me | Theorems.hex_e6.hex_53.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:03.824136+00:00
-- url     : https://prove2.me/theorems/e653a0f6-a88a-5410-9a9f-1fec745b5378
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum val   sub one ne zero ae7e2bb36841: P2 M Discrete Groups sglob Stick GSDatum val   sub one ne zero ae7e2bb36841
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum val   sub one ne zero ae7e2bb36841 construction uses the P2 M Discrete Groups sglob Stick GSDatum val   sub one ne zero ae7e2bb36841 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L77-L79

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

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841 : Q.intValuation (D.ζ - 1) ≠ 0 := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«val_ζ_sub_one_ne_zero» := P2M_DiscreteGroups_sglob_Stick_GSDatum_val___sub_one_ne_zero_ae7e2bb36841
