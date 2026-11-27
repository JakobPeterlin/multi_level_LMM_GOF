import Lake
open Lake

/-- Print the Lake hashes of the given files: the line-ending-normalised text hash for `.lean`
sources (the hash Lake records in a module's `.trace`) and the byte hash otherwise (the hash
Lake records in `.olean.hash`).  Used by `check.py` to confirm that the built `.olean` files of
the reference project were compiled from the vendored sources. -/
def main (args : List String) : IO Unit := do
  for a in args do
    let h ← if a.endsWith ".lean" then computeTextFileHash a else computeBinFileHash a
    IO.println s!"{h.toString} {a}"
