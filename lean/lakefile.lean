import Lake
open Lake DSL

package «GeoLib» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

@[default_target]
lean_lib «GeoLib» where

@[default_target]
lean_lib «GeoLibOpenProblems» where
  roots := #[`GeoLib.OpenProblems]

@[default_target]
lean_lib «GeoLibModel» where
  roots := #[`GeoLib.Model.R2]

@[default_target]
lean_lib «GeoLibMathlib» where
  roots := #[`GeoLib.Mathlib, `GeoLib.Mathlib.Theorems]
