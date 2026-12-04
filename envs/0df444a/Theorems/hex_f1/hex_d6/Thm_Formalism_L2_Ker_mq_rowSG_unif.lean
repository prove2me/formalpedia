-- Prove2me | Theorems.hex_f1.hex_d6.Thm_Formalism_L2_Ker_mq_rowSG_unif
-- name    : Formalism.L2.Ker.mq_rowSG_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:37:09.957797+00:00
-- url     : https://prove2.me/theorems/f1d6ca51-e39a-523f-bf61-788a922c8bf2
-- title:
--   Ker: mq row SG unif
-- statement:
--   The Ker construction uses the mq row SG unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MqRowSGUnif.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/MqRowSGUnif.lean#L63-L77

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col

theorem Formalism.L2.Ker.mq_rowSG_unif {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) :
    ∀ P : rowSG Pr sel mu, ((Col.qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 := by sorry
