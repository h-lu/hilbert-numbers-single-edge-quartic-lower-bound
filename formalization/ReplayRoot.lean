import LeanChecker

-- The CLI interprets Waterdrop as a prefix and launches replay of every
-- submodule again. Use the same kernel entry point for this single root.
#eval replayFromImports `Waterdrop
