import Lake
open Lake DSL

package «pyc-hw-model» where
  version := v!"0.1.0"

@[default_target]
lean_lib PycHwModel where
  roots := #[`PycHwModel]

@[default_target]
lean_exe «pyc-fourstate-oracle» where
  root := `DifferentialMain
