-- Prove2me | Theorems.hex_fa.hex_f0.Thm_P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816
-- name    : P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:24.649187+00:00
-- url     : https://prove2.me/theorems/faf01ca5-7985-5a37-bfcc-2b5bba1611f1
-- title:
--   P2 M Discrete Groups sglob Stick GSDatum   sub one mem b47e0f660816: P2 M Discrete Groups sglob Stick GSDatum   sub one mem b47e0f660816
-- statement:
--   The P2 M Discrete Groups sglob Stick GSDatum   sub one mem b47e0f660816 construction uses the P2 M Discrete Groups sglob Stick GSDatum   sub one mem b47e0f660816 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L60-L66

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

theorem P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816 : D.ζ - 1 ∈ Q.asIdeal := by sorry

alias «DiscreteGroups».«sglob».«Stick».«GSDatum».«ζ_sub_one_mem» := P2M_DiscreteGroups_sglob_Stick_GSDatum___sub_one_mem_b47e0f660816
