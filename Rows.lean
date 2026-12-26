import First
open Circles
def main : IO Unit := do
  for i in List.range 1201 do
    IO.println s!"{i} {firstExec i}"
