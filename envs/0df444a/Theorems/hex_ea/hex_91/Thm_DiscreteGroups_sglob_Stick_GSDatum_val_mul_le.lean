-- Prove2me | Theorems.hex_ea.hex_91.Thm_DiscreteGroups_sglob_Stick_GSDatum_val_mul_le
-- name    : DiscreteGroups.sglob.Stick.GSDatum.val_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:09.958714+00:00
-- url     : https://prove2.me/theorems/ea916560-6c20-5eaf-a5ae-2416cc74be0b
-- title:
--   GSDatum: val mul le
-- statement:
--   The GSDatum construction uses the val mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean#L16-L20

import Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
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

theorem DiscreteGroups.sglob.Stick.GSDatum.val_mul_le {χ₁ χ₂ : MulChar k A} (h : χ₁ * χ₂ ≠ 1) :
    Q.intValuation (gaussSum χ₁ D.ψ) * Q.intValuation (gaussSum χ₂ D.ψ) ≤
      Q.intValuation (gaussSum (χ₁ * χ₂) D.ψ) := by sorry
