-- Prove2me | Theorems.hex_92.hex_dc.Thm_Nonadditivity_Channels_KrausChannel_productEnsemble_information
-- name    : Nonadditivity.Channels.KrausChannel.productEnsemble_information
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T01:17:27.362834+00:00
-- url     : https://prove2.me/theorems/92dcf5c8-057b-5933-9696-4eb55b2309e0
-- title:
--   Holevo information of independent product ensembles
-- statement:
--   For any two finite quantum channels and independently selected output ensembles, the Holevo information of the product ensemble equals the sum of their Holevo informations. This identity concerns the specified ensembles before optimization over encodings.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/HolevoTensorSuperadditivity.lean#L159

import Definitions.hex_dd.hex_29.Def_CapacityGap_ProductOutputEnsembles
open Nonadditivity Nonadditivity.Channels

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem Nonadditivity.Channels.KrausChannel.productEnsemble_information (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).information = e.information + f.information := by sorry
