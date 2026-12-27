-- ProofOven Neovim helper: LSP, commands, and optional devicons
local M = {}

function M.setup(opts)
  opts = opts or {}
  local oven_bin = opts.bin or "oven"

  -- Register `.oven` and `.kitchen` icons when nvim-web-devicons is installed
  local ok_icons, devicons = pcall(require, "nvim-web-devicons")
  if ok_icons then
    devicons.set_icon({
      oven = { icon = "🔥", color = "#F59E0B", name = "ProofOven" },
      pohint = { icon = "💡", color = "#FBBF24", name = "ProofOvenHint" },
      kitchen = { icon = "🍳", color = "#D97706", name = "ProofOvenKitchen" },
    })
  end

  -- Auto-start `oven lsp --stdio` on `.oven` buffers
  vim.api.nvim_create_autocmd("FileType", {
    pattern = "oven",
    callback = function(args)
      if vim.fn.executable(oven_bin) == 0 then
        return
      end
      local root = vim.fs.root(args.buf, { "ProofOven.kitchen", ".git" }) or vim.fn.getcwd()
      vim.lsp.start({
        name = "proofoven",
        cmd = { oven_bin, "lsp", "--stdio" },
        root_dir = root,
      })
      if opts.inlay_hints ~= false and vim.lsp.inlay_hint then
        vim.lsp.inlay_hint.enable(true, { bufnr = args.buf })
      end
    end,
  })

  -- Handy user commands
  vim.api.nvim_create_user_command("OvenBake", function()
    vim.cmd("split | terminal " .. vim.fn.shellescape(oven_bin) .. " bake " .. vim.fn.shellescape(vim.fn.expand("%")))
  end, {})
  vim.api.nvim_create_user_command("OvenRoast", function()
    vim.cmd("split | terminal " .. vim.fn.shellescape(oven_bin) .. " roast " .. vim.fn.shellescape(vim.fn.expand("%")))
  end, {})
end

return M
