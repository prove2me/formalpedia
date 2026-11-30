-- Prove2me | Theorems.hex_e2.hex_f5.Thm_Formalism_L2_NX_embLL_embEL0
-- name    : Formalism.L2.NX.embLL_embEL0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:04:43.018219+00:00
-- url     : https://prove2.me/theorems/e2f56a90-037d-5722-a32f-af0a1c4c7554
-- title:
--   NX: emb LL emb EL0
-- statement:
--   The NX construction uses the emb LL emb EL0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingHomOfBaseOrderToFraction.lean#L207-L212

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open Formalism.L2.NX
attribute [instance] MtVReal.acg MtVReal.mod MtVReal.fd

theorem Formalism.L2.NX.embLL_embEL0 (D : D7) (t : D.what₂.Tau) (x : D.host.E) :
    D.what₂.embLL ((embEL0 D (D.host.sigmaOf ((D.eTau t : D.R.Psi) : D.R.GG) x) : ↥D.LL0) :
      D.what₂.LL) = embT D t x := by sorry
