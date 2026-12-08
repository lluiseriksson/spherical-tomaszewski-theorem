import Lake
open Lake DSL

package sphericalTomaszewski where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib SphericalTomaszewski where
  srcDir := "lean"
