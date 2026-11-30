-- Prove2me | Theorems.hex_e4.hex_39.Thm_Formalism_L2_SG_Pf_ProdEApprox_entIn_sandwich
-- name    : Formalism.L2.SG.Pf.ProdEApprox.entIn_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:21:41.84798+00:00
-- url     : https://prove2.me/theorems/e4397927-96ec-58c4-903b-73aaaf4ac807
-- title:
--   Prod EApprox: ent In sandwich
-- statement:
--   The Prod EApprox construction uses the ent In sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L17-L20

import Mathlib
import Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
import Definitions.hex_23.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EntInSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
open Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} {L : LocAt F E sig p} {n : ℕ}

theorem Formalism.L2.SG.Pf.ProdEApprox.entIn_sandwich {P Q X : Matrix (Fin n) (Fin n) L.Ep} {sP sQ c : L.Fp}
    (hP : ∀ i j, algebraMap L.Fp L.Ep sP * P i j ∈ L.O) (hQ : ∀ i j, algebraMap L.Fp L.Ep sQ * Q i j ∈ L.O)
    (hX : EntIn (latS L (sP * (sQ * c))) X) : EntIn (latS L c) (P * X * Q) := by sorry
