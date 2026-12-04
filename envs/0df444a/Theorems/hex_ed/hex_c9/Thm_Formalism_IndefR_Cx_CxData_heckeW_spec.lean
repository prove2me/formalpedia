-- Prove2me | Theorems.hex_ed.hex_c9.Thm_Formalism_IndefR_Cx_CxData_heckeW_spec
-- name    : Formalism.IndefR.Cx.CxData.heckeW_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:45:44.828882+00:00
-- url     : https://prove2.me/theorems/edc956ea-0ba4-5f8e-b334-39cd59b9eda5
-- title:
--   Cx Data: hecke W spec
-- statement:
--   The Cx Data construction uses the hecke W spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsSumOfMemISup.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsSumOfMemISup.lean#L197-L203

import Mathlib
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_70.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsSumOfMemISup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} {X : CxData A} {fc : DefSub A → DefFace Bs} {cr : Crd A fc} {b : Bool}

theorem Formalism.IndefR.Cx.CxData.heckeW_spec (hk : X.KForm b) (he : X.EWnorm b) (hn : 0 < X.nP b) (hP : X.PartsW b)
    (hK : ∀ j y, y ∈ ⨆ p, X.WpK b j p) (cf : ConvFace Bs) : Nonempty (X.HeckeWC b cf) := by sorry
